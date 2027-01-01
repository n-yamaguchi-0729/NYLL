"""Fill missing modules from pinned public Linux releases; the caller must rehash before compiling."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess as sp
import tarfile
import tempfile

NY = Path('.lake/build')
ST = Path('.lake/packages/Stacks/.lake/build')
BASE = 'stacks-4.37.0-base'
STACKS_PIN = 'eb0a4de82637b391b4d9847df34c25de628507db'
DIR = Path(__file__).resolve().parent
PART = re.compile(r"(?:[A-Za-z0-9_']+/)*[A-Za-z0-9_']+")
OUTPUT = re.compile(r'(?:trace|(?:olean(?:\.server|\.private)?|ilean|ir(?:\.sig)?|c)(?:\.hash)?)')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(names):
    return hashlib.sha256(('\n'.join(sorted(names))+'\n').encode()).hexdigest()


def completed():
    names = set()
    for tree in (NY, ST):
        home = tree/'lib/lean'
        for obj in home.rglob('*.olean'):
            if obj.with_suffix('.trace').is_file():
                names.add('.'.join(obj.relative_to(home).with_suffix('').parts))
    return names


def free(n):
    require(shutil.disk_usage('.').free > (10 << 30) + n, 'Not enough scratch space')


def fetch(repo, tag, parts, full, dest):
    require(re.fullmatch('[A-Za-z]+', repo) and
            (tag == BASE or re.fullmatch(r'cache-[a-f0-9]{40}-linux-x86_64', tag)), 'Bad asset origin')
    url = 'https://github.com/n-yamaguchi-0729/' + repo + '/releases/download/' + tag + '/'
    free(sum(p['size'] for p in parts))
    with dest.open('xb') as out:
        for part in parts:
            name = part['name']
            require(re.fullmatch('[a-z0-9.-]+', name), 'Bad asset name')
            start = out.tell()
            for attempt in range(3):
                out.seek(start)
                out.truncate()
                h = hashlib.sha256()
                with sp.Popen(['curl', '-fsSL', '--proto', '=https', '--max-time', '420',
                               '--connect-timeout', '15', url+name], stdout=sp.PIPE) as proc:
                    while block := proc.stdout.read(2**20):
                        require(out.tell()-start+len(block) <= part['size'], 'Extra asset data')
                        h.update(block)
                        out.write(block)
                    rc = proc.wait()
                if rc == 0 and out.tell()-start == part['size']:
                    break
            require(rc == 0 and out.tell()-start == part['size'] and h.hexdigest() == part['sha256'],
                    'Part mismatch: ' + name)
    with dest.open('rb') as f:
        require(hashlib.file_digest(f, 'sha256').hexdigest() == full, 'Archive mismatch')


def classify(path, standalone):
    """Allow ordinary module outputs only. No aggregate NYLL entry points are imported."""
    p = PurePosixPath(path)
    require(not p.is_absolute() and '..' not in p.parts and '\\' not in path, 'Unsafe path')
    for root in ((ST,) if standalone else (NY, ST)):
        for sub in ['lib/lean/', 'ir/']:
            prefix = ('' if standalone else root.as_posix() + '/') + sub
            if path.startswith(prefix):
                stem, sep, ext = path[len(prefix):].partition('.')
                if not sep or not PART.fullmatch(stem) or not OUTPUT.fullmatch(ext):
                    return
                module = stem.replace('/', '.')
                if root == NY:
                    if not module.startswith('Nyll.') or module == 'Nyll.All':
                        return
                elif module.split('.')[0] not in ('Stacks', 'StacksCore', 'StacksFrontier'):
                    return
                if (sub == 'ir/') != (ext in ('c', 'c.hash')):
                    return
                return module, root/(sub+stem+'.'+ext), ext


def unpack(path, have, standalone=None):
    found, copied, traces = set(), set(), set()
    with sp.Popen(['zstd', '-qdc', str(path)], stdout=sp.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode='r|', bufsize=1024*1024) as tar:
            for m in tar:
                require(m.isdir() or (m.isfile() and not m.issparse()), 'Unsupported archive member')
                if m.isdir():
                    continue
                result = classify(m.name, standalone is not None)
                if not result:
                    continue
                name, target, ext = result
                if ext == 'olean':
                    found.add(name)
                if name in have or (standalone is not None and name not in standalone):
                    continue
                require(0 <= m.size <= 512*1024**2, 'Oversize module')
                require(target.resolve() == Path.cwd()/target and not target.is_symlink(), 'Unexpected link')
                target.parent.mkdir(exist_ok=True, parents=True)
                # Never replace any existing output, even if it is incomplete.
                if target.exists():
                    require(target.is_file(), 'Unexpected directory')
                    continue
                if ext == 'olean':
                    if len(copied) % 128 == 0:
                        free(0)
                    copied.add(name)
                if ext == 'trace':
                    traces.add(name)
                with tar.extractfile(m) as src, target.open('xb') as out:
                    shutil.copyfileobj(src, out, 1024*1024)
                    require(out.tell() == m.size, 'Truncated output')
        while proc.stdout.read(2**20):
            pass
        require(proc.wait() == 0, 'Invalid zstd stream')
    expected = found-have if standalone is None else standalone
    require(expected == copied == traces, 'Missing output pair or partial collision')
    return found, copied


def restore(plan, tmp):
    have = completed()
    require(digest(have) == plan['checkpoint'] and len(have) == 31877, 'Unexpected initial objects')
    for row in plan['donors']:
        repo = row['name']
        archive = tmp/(repo+'.tar.zst')
        print('Importing missing objects only:', repo, flush=True)
        fetch(repo, 'cache-'+row['rev']+'-linux-x86_64', row['assets'], row['sha256'], archive)
        found, copied = unpack(archive, have)
        require(digest(found) == row['modules'] and len(copied) == row['add'][0], 'Scope changed: '+repo)
        have.update(copied)
        archive.unlink()
        print('Added', len(copied), 'total', len(have), flush=True)
    index = tmp/'index.json'
    fetch('Stacks', BASE, [dict(name='index-36577.json', size=plan['indexSize'], sha256=plan['index'])],
          plan['index'], index)
    data = json.loads(index.read_bytes())
    require(data['source_commit'] == STACKS_PIN and data['config']['platform'] == 'Linux-x86_64',
            'Wrong Stacks commit or platform')
    groups = {}
    for m in plan['stacks']:
        require(m not in have, 'Repeated module')
        groups.setdefault(data['entries'][m]['tag'], set()).add(m)

    def chunk(key):
        origin = data['origins'][key]
        require(re.fullmatch(r'local-\d+-\d+', key) and origin['release'] == BASE
                and origin['assets'] == [key+'.tar.zst'] and origin['digests'] == [origin['sha256']],
                'Wrong chunk source')
        path = tmp/(key+'.tar.zst')
        fetch('Stacks', BASE, [dict(name=path.name, size=origin['sizes'][0], sha256=origin['sha256'])],
              origin['sha256'], path)
        return key, path

    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for key, path in pool.map(chunk, sorted(groups)):
            found, copied = unpack(path, have, groups[key])
            require(found == set(data['chunks'][key]['modules']), 'Inconsistent chunk')
            have.update(copied)
            path.unlink()
    require(have == completed() and digest(have) == plan['union'] and len(have) == 51487,
            'Incomplete reuse. Stop before starting any compilation')
    print('Checking', len(have), 'cached modules. Remaining:', plan['remaining'][0], flush=True)
    # These 56 roots span exactly the 51,487 dependency-closed imported modules.
    sp.run(['lake','--no-ansi','--rehash','--no-build','--wfail','build',
            *('+'+n for n in plan['roots'])], check=True, timeout=1800)
    print('Lake accepted all checkpoint and release objects', flush=True)


def main():
    require(os.environ['GITHUB_REPOSITORY'] == 'n-yamaguchi-0729/NYLL'
            and os.environ['GITHUB_REF'] == 'refs/heads/main'
            and os.environ['RUNNER_ENVIRONMENT'] == 'github-hosted'
            and Path.cwd() == Path(os.environ['GITHUB_WORKSPACE']).resolve(), 'Unexpected runner')
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as temp:
        restore(json.loads((DIR/'donors.json').read_bytes()), Path(temp))


if __name__ == '__main__':
    main()
