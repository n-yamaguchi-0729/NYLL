"""Guard an interrupted main build and isolate the proof verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import threading
import time
import urllib.request

REPO = 'n-yamaguchi-0729/NYLL'
BUILD = '30f50e67f6c01968ce7585e1bf8be2d38398dc80'
RUN = 52715689550
PRIOR_RUN = 52858730795
PRIOR_HEAD = 'bb950d7855c04d8e43a67ef2b95b200165d70122'
SAVED_JOB = 164480504591
LOST_JOB = 164023067010
SAVED_CONFIG = '783d978c0294a7789956b832ab49383a93fab7fd564ed39d69db9f3d4a10d013'
PLAN = 'a16938770d1eec58a919884805e90553809019fd1c17b6ab86dd6fd362d25b05'
V = Path('.github/scripts/publication/verification')
TEMP = Path(os.getenv('RUNNER_TEMP', '/tmp'))
OUTPUT = Path('tmp/checks')
SHARD = os.getenv('GROUP_NAME', '')
SHARDS = {f'check-{n:02}' for n in range(1, 59)}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def get(path, raw=False):
    base = 'https://api.github.com/repos/' + REPO + '/'
    url = base + (path if path.startswith('commits/') else 'actions/' + path)
    for attempt in range(4):
        req = urllib.request.Request(url, headers={'User-Agent': 'NYLL-checkpoint'})
        req.add_unredirected_header('Authorization', 'Bearer ' + os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                return response.read().decode('utf8', 'replace') if raw else json.load(response)
        except OSError:
            if attempt == 3:
                raise
            time.sleep(3 * (attempt + 1))


def plan_guard():
    p = json.loads(Path('tmp/evidence/plan.json').read_bytes())
    require(p.pop('commit') == os.environ['GITHUB_SHA'], 'Checkout mismatch')
    fingerprint = hashlib.sha256(json.dumps(p, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    require(fingerprint == PLAN, 'Inputs, entry points or scope coverage differ from the original main run')


PRIOR_BUILD = '1f8fc049ed1d5081685244915c32de4e8012fdce'
PRIOR_BUILD_RUN = 53088138343


def preceding_build():
    previous = get(f'runs/{PRIOR_BUILD_RUN}')
    require(previous['head_sha'] == PRIOR_BUILD and previous['id'] == PRIOR_BUILD_RUN
            and previous['run_attempt'] == 2 and previous['event'] == 'workflow_dispatch'
            and previous['status'] == 'completed' and previous['conclusion'] == 'failure'
            and previous['head_branch'] == 'main' and not previous['repository']['private']
            and previous['repository']['full_name'] == previous['head_repository']['full_name'] == REPO
            and previous['path'] == '.github/workflows/resume-proofs.yml', 'Unexpected preceding run')
    return PRIOR_BUILD_RUN, 2, PRIOR_BUILD


def checkpoint():
    env = os.environ
    require(env['GITHUB_REPOSITORY'] == REPO and env['GITHUB_REF'] == 'refs/heads/main',
            'Wrong repository or branch')
    run = int(env['GITHUB_RUN_ID'])
    current = env['GITHUB_SHA']
    attempt = int(env['GITHUB_RUN_ATTEMPT'])
    trigger = json.loads(Path(env['GITHUB_EVENT_PATH']).read_bytes())
    require(env['GITHUB_EVENT_NAME'] in ('workflow_dispatch', 'push') or
            (env['GITHUB_EVENT_NAME'] == 'workflow_run' and trigger['workflow_run']['id'] == RUN),
            'Invalid continuation trigger')
    started = get(f'workflows/resume-proofs.yml/runs?head_sha={current}&per_page=100')
    require(started['total_count'] == 1 and started['workflow_runs'][0]['id'] == run,
            'Another continuation exists; never restart from the beginning')
    original = get(f'runs/{RUN}')
    require(original['head_sha'] == BUILD and original['head_branch'] == 'main'
            and original['id'] == RUN and original['name'] == 'Lean'
            and original['head_repository']['full_name'] == REPO and original['event'] == 'push'
            and original['conclusion'] == 'failure' and original['run_attempt'] == 1,
            'Only the original, interrupted main run can be continued')
    oldjobs = get(f'runs/{RUN}/jobs?per_page=100')['jobs']
    require(any(j['name'] == 'verify / audit' and j['conclusion'] == 'success' for j in oldjobs)
            and any(j['name'] == 'verify / build' and j['conclusion'] == 'failure' for j in oldjobs),
            'Original audit did not pass, or original build did not fail')
    require(env['GITHUB_EVENT_NAME'] == 'workflow_dispatch' and env['CONFIG_HASH'] == SAVED_CONFIG
            and current != PRIOR_HEAD and run not in (PRIOR_RUN, PRIOR_BUILD_RUN, RUN) and attempt >= 1,
            'Only the dedicated main continuation may restore these inputs')
    if attempt == 1:
        commit = get(f'commits/{current}?per_page=100')
        require(commit['sha'] == current and [p['sha'] for p in commit['parents']] == [PRIOR_BUILD]
                and {f['filename'] for f in commit['files']} ==
                {".github/scripts/resume_proofs.py", ".github/workflows/proof-check.yml",
                 ".github/scripts/donors.json", ".github/scripts/seed_release.py"}
                and all(f['status'] == ('modified' if f['filename'] in
                    {'.github/scripts/resume_proofs.py', '.github/workflows/proof-check.yml'} else 'added')
                    for f in commit['files']),
                'Recovery must be a CI-only child of the pinned source commit')
    oldrun, prev, head = preceding_build() if attempt == 1 else (run, attempt - 1, current)
    jobs = get(f'runs/{oldrun}/attempts/{prev}/jobs?per_page=100')['jobs']
    failed = [j for j in jobs if j['name'] == 'verify / build' and j['conclusion'] == 'failure']
    require(len(failed) == 1 and failed[0]['head_sha'] == head, 'No interrupted build in this attempt')
    job = failed[0]
    require(job['run_attempt'] == prev and job['run_id'] == oldrun and job['status'] == 'completed'
            and (attempt > 1 or job['id'] == SAVED_JOB), 'Wrong saved attempt')
    steps = {s['name']: s['conclusion'] for s in job['steps']}
    require(steps.get('Build all sources and recheck their traces') == 'failure'
            and steps.get('Keep progress after a timeout or failure') == 'success',
            'Missing checkpoint, or sources are already complete')
    key = f"nyll437-{env['CONFIG_HASH']}-{head}-{oldrun}-{prev}"
    require(re.fullmatch('nyll437-[0-9a-f]{64}-[0-9a-f]{40}-[0-9]+-[0-9]+', key), 'Invalid key')
    log = get(f"jobs/{job['id']}/logs", raw=True)
    require('Process completed with exit code 124.' in log and ('Cache saved with key: ' + key) in log
            and not re.search(r'(?i)(?:\berror: |no space left|out of memory|failed to save|✖ \[)', log),
            'Not a clean time limit with saved progress')
    counts = re.findall(r'Restored modules with traces: ([1-9]\d*)', log)
    reused = re.findall(r'Reused all ([1-9]\d*) previous objects without changes', log)
    if attempt == 2:
        require(counts == ['31877'] and reused == ['31877', '51487']
                and 'Lake accepted all checkpoint and release objects' in log,
                'Initial imported closure was not fully checked')
    else:
        require(len(counts) == 1 and counts == reused, 'Invalid restore totals')
    require(len(counts) == 1
            and 'timeout --kill-after=2m 255m lake --no-ansi --rehash --wfail build +Nyll' in log
            and re.findall(r'Cache saved with key:\s*(\S+)', log) == [key]
            and re.findall(r'Process completed with exit code (\d+)\.', log) == ['124'],
            'Wrong timeout or incomplete reuse evidence')
    rows = get('caches?ref=refs%2Fheads%2Fmain&key=' + key)['actions_caches']
    matches = [c for c in rows if c['key'] == key and c['ref'] == 'refs/heads/main' and c['size_in_bytes'] > 0]
    require(len(matches) == 1, 'Exact checkpoint missing or evicted')
    if attempt == 1:
        material = log.replace('\r\n', '\n').encode()
        require(matches[0]['size_in_bytes'] == 5143479789 and matches[0]['id'] == 13070929178
                and hashlib.sha256(material).hexdigest() ==
                '7a68feb41d2f6a67cc893a9d1ecb621b0e7a431159d108bad15bf75060d4c0b0'
                and 'Reused all 28115 previous objects without changes' in log,
                'Unexpected original checkpoint or previous objects changed')

    if attempt > 1:
        require((attempt == 2 or int(counts[0]) > 51487)
                and re.search(r'\[\d+/\d+\] Built Nyll\.', log), 'No new work confirmed')
    print('Exact saved checkpoint', key, matches[0]['size_in_bytes'], flush=True)
    with open(env['GITHUB_OUTPUT'], 'a') as f:
        print('key=' + key, file=f)


def restored():
    roots = [Path('.lake/build/lib/lean'), Path('.lake/packages/Stacks/.lake/build/lib/lean')]
    completed = [p for root in roots for p in root.rglob('*.olean') if p.with_suffix('.trace').is_file()]
    require(completed, 'No completed modules in the saved checkpoint; refusing a clean build')
    if os.getenv('GITHUB_RUN_ATTEMPT') == '1':
        require(len(completed) == 31877, 'Incomplete restored object set')
    else:
        require(len(completed) > 51487, 'Stalled checkpoint')
    print('Restored modules with traces:', len(completed), flush=True)
    Path('tmp').mkdir(exist_ok=True)
    Path('tmp/restored.json').write_text(json.dumps({str(p): p.stat().st_mtime_ns for p in completed}))


def unchanged():
    before = json.loads(Path('tmp/restored.json').read_bytes())
    changed = [p for p, stamp in before.items() if not Path(p).is_file() or Path(p).stat().st_mtime_ns != stamp]
    require(not changed, 'Previously completed objects changed: ' + repr(changed[:4]))
    print('Reused all', len(before), 'previous objects without changes')


def release_setup_inputs():
    """Drop only the transient --setup files on this disposable runner."""
    root = Path.cwd()
    require(os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and os.environ.get('GITHUB_REF') == 'refs/heads/main'
            and root == Path(os.environ['GITHUB_WORKSPACE']).resolve(), 'Unexpected compiler workspace')
    entries = []
    for base in (root / '.lake/build/ir', root / '.lake/packages/Stacks/.lake/build/ir'):
        require(base.resolve(strict=True) == base and base.is_dir() and not base.is_mount(),
                'Unexpected compiler scratch root')
        for file in base.rglob('*.setup.json'):
            require(file.resolve(strict=True) == file and file.is_file() and not file.is_symlink()
                    and file.stat().st_nlink == 1, 'Unexpected setup file')
            entries.append((file, file.stat().st_size))
    for file, _ in entries:
        file.unlink()
    print('Released compiler-only setup inputs:', len(entries), 'bytes:', sum(n for _, n in entries),
          flush=True)


def release_mathlib():
    """Free only this hosted job's disposable dependency output after compilation."""
    import shutil
    root = Path.cwd()
    cache = root / '.lake/packages/mathlib/.lake/build'
    require(os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and root == Path(os.environ['GITHUB_WORKSPACE']).resolve()
            and cache.resolve(strict=True) == cache and cache.is_dir()
            and not cache.is_mount() and shutil.rmtree.avoids_symlink_attacks,
            'Unsafe dependency output path')
    for output in (root / '.lake/build', root / '.lake/packages/Stacks/.lake/build'):
        require(output.resolve(strict=True) == output and output.is_dir(), 'Unexpected object path')
    shutil.rmtree(cache)


def snapshot():
    values = {row.split(':')[0]: int(row.split()[1]) * 1024
              for row in Path('/proc/meminfo').read_text().splitlines()
              if row.startswith(('MemAvailable:', 'SwapFree:', 'SwapTotal:'))}
    directory = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::') and (directory / line[3:].lstrip('/')).is_dir():
            directory = directory / line[3:].lstrip('/')
            break
    for key in ['memory.current', 'memory.high', 'memory.max', 'memory.peak',
                'memory.swap.current', 'memory.events', 'memory.pressure']:
        path = directory / key
        if path.is_file():
            values[key] = path.read_text().strip().replace('\n', ' ')
    values['utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    values['stage'] = next((k for k in ['replay', 'nanoda', 'coverage', 'export', 'selection',
                                         'inventory', 'build'] if (OUTPUT / (k + '.json')).exists()), 'init')
    print('Runner resources:', json.dumps(values), flush=True)
    with Path('tmp/resources.log').open('a') as f:
        print(json.dumps(values), file=f)


def no_build(command):
    require(command[:5] == ['lake', '--no-ansi', '--rehash', '--wfail', 'build']
            and len(command) > 5 and all(x.startswith('+') for x in command[5:]),
            'Unexpected Lake invocation')
    return [*command[:3], '--no-build', *command[3:]]


def verify():
    """Use all seven upstream stages. The only command change forbids compilation."""
    sys.path.insert(0, str(V.resolve()))
    from verify import Pipeline

    class CachedPipeline(Pipeline):
        def stage(self, name, command=None, **options):
            if name == 'build':
                command = no_build(command)
                print('Read-only Lake check:', command[:6], flush=True)
            result = super().stage(name, command, **options)
            if name == 'coverage':
                # All inventory records have been sealed and validated.
                import gc
                self.inventory = {}
                self.summary = {}
                gc.collect()
            return result

    tools = TEMP / 'tools'
    args = argparse.Namespace(package_root=Path.cwd(), manifest=Path('tmp/evidence/modules.json'),
                              config=Path('.github/scripts/proof-manifest-config.json'),
                              output=OUTPUT, shard=SHARD, phase='full', nanoda_threads=1,
                              exporter_checkout=tools / 'lean4export',
                              nanoda_checkout=tools / 'nanoda_lib',
                              nanoda_binary=tools / 'nanoda_lib/target/release/nanoda_bin')
    stop = threading.Event()

    def monitor():
        while not stop.wait(30):
            snapshot()

    snapshot()
    watcher = threading.Thread(target=monitor, daemon=True)
    watcher.start()
    try:
        return CachedPipeline(args).execute()
    finally:
        stop.set()
        watcher.join()
        snapshot()


def isolation_available():
    controllers = Path('/sys/fs/cgroup/cgroup.controllers')
    return (Path('/run/systemd/system').is_dir() and controllers.is_file()
            and 'memory' in controllers.read_text().split())


def run_isolated():
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD in SHARDS,
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'verify']
    snapshot()
    # Limit the unprivileged verifier separately so the runner can report failures.
    if isolation_available():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + SHARD
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        probe = ('cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
                     'test "$(cat "$cg/memory.high")" = "$1" && test "$(cat "$cg/memory.max")" = "$2"')
        page = os.sysconf('SC_PAGE_SIZE')
        high -= high % page
        hard -= hard % page
        options.extend(['-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard)])
        if sp.run([*options, '/bin/sh', '-ec', probe, 'probe', str(high), str(hard)]).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    raise RuntimeError('Hosted verifier memory isolation unavailable')


if __name__ == '__main__':
    operations = {'release-setup': release_setup_inputs, 'checkpoint': checkpoint, 'plan': plan_guard, 'restored': restored,
                  'unchanged': unchanged, 'isolate': run_isolated, 'verify': verify, 'release-mathlib': release_mathlib}
    if len(sys.argv) != 2 or sys.argv[1] not in operations:
        raise SystemExit('Expected a checkpoint or proof verification operation')
    sys.exit(operations[sys.argv[1]]())
