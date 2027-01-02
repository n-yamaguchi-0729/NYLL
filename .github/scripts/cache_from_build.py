"""Accept only the exact, audited public main build. Retain original provenance on reuse."""
import sys, os, re
import publish_cache as pc
from publish_cache import api, check, cmd, repo, rev, run

def inspect():
    check(repo == 'n-yamaguchi-0729/NYLL' and re.fullmatch(r'[0-9a-f]{40}',rev) and run.isdigit(),'Incorrect target')
    check(os.environ['GITHUB_EVENT_NAME']=='workflow_run' and os.environ['GITHUB_REF']=='refs/heads/main','Not main')
    r=api('/actions/runs/'+run)
    check(r['id']==int(run) and r['path']=='.github/workflows/libraries.yml' and r['name']=='Lean build'
          and r['head_branch']=='main' and r['event'] in ('push','workflow_dispatch')
          and r['head_repository']['full_name']==r['repository']['full_name']==repo
          and not r['repository']['private'] and r['status']=='completed' and r['conclusion']=='success',
          'Invalid upstream build')
    check(cmd('git','rev-parse','HEAD')==rev,'Checkout mismatch')
    if r['head_sha']!=rev or api('/git/ref/heads/main')['object']['sha']!=rev:
        print('Superseded by a newer main revision')
        return 'obsolete'
    jobs=api('/actions/runs/'+run+'/jobs?filter=latest&per_page=100')
    check(jobs['total_count']==len(jobs['jobs'])==1,'Unexpected job count')
    job=jobs['jobs'][0]
    check(job['name']=='Lean build' and job['conclusion']=='success' and job['head_sha']==rev
          and job['run_id']==int(run),'Unverified build')
    def get(name):
        a=[s['conclusion'] for s in job['steps'] if s['name']==name]
        check(len(a)==1,'Missing or ambiguous step '+name)
        return a[0]
    compiled=get('Build Nyll')
    extras=[get(s) for s in ('Recheck traces and package objects','Upload checked Lean objects')]
    if compiled=='success':
        check(extras==['success','success'],'Build outputs not published to Actions')
        return 'fresh'
    check(compiled=='skipped' and extras==['skipped','skipped']
          and get('Reuse the successful build only for identical Lean inputs')=='success','No valid reuse')
    raw=cmd('git','ls-tree','HEAD','--','Nyll','Nyll.lean','lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain','.gitattributes')
    check(pc.hashlib.sha256((raw+'\n').encode()).hexdigest()=='c200156bcb44fa765e5079eed99663219bc33696d1229daaa1ae6c2953f408c0','Reused inputs have changed')
    old=api('/actions/jobs/164739352362')
    check(old['id']==164739352362 and old['run_id']==53197921723 and old['head_sha']=='02e67fb83b8a8259a5446947b3a18bc72b7f5de5' and
          old['conclusion']=='success' and old['name'] in ('verify / build','build') and
          any(s['name']=='Build all sources and recheck their traces' and s['conclusion']=='success'
              for s in old['steps']),'Invalid original build')
    rel=api('/releases/tags/cache-02e67fb83b8a8259a5446947b3a18bc72b7f5de5-linux-x86_64')
    check(not rel['draft'] and not rel['prerelease'] and rel['tag_name']=='cache-02e67fb83b8a8259a5446947b3a18bc72b7f5de5-linux-x86_64','Invalid release')
    actual={a['name']:(a['size'],a['digest']) for a in rel['assets'] if a['state']=='uploaded'}
    expected={'objects.tar.zst.part-001': (1992294400, 'sha256:b091af33f23d01643bd9de09b92e0d0453f4884a4281fb7d4d13a1f6e9af28f7'), 'objects.tar.zst.part-002': (1992294400, 'sha256:7a9d1f97ff2775d2e3dd8b9480fa4c00f87e42da3cf5ad36ce4e678b09dd408c'), 'objects.tar.zst.part-003': (1992294400, 'sha256:ff833f7406bc120c9810793a1884f1060395d27a507980e3ce14d192ee01428f'), 'objects.tar.zst.part-004': (1992294400, 'sha256:04846b2a95077b59698301c34c4d1a56729fc9b6a84cee76dd08e76487b37722'), 'objects.tar.zst.part-005': (724226725, 'sha256:d75dac3d6dd7849a0716f6b4824e8425af1fec0be4203bbe2eb3faabdb38e3ed')}
    check(all(actual.get(k)==v for k,v in expected.items()),'Existing release does not match published digests')
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as out:
        print('Identical inputs. Verified [published objects]('+rel['html_url']+') against their recorded SHA-256 digests.',file=out)
    return 'reused'

def release():
    check(inspect()=='fresh','Only a new checked build can be published')
    audit=api('/actions/runs/'+os.environ['GITHUB_RUN_ID']+'/jobs?filter=latest&per_page=100')
    check(audit['total_count']==len(audit['jobs']),'Incomplete audit lookup')
    jobs=[j for j in audit['jobs'] if j['name']=='Audit cache inputs']
    check(len(jobs)==1 and jobs[0]['head_sha']==rev and jobs[0]['conclusion']=='success'
          and any(s['name']=='Validate the pinned exporter and both kernels before the full build'
                  and s['conclusion']=='success' for s in jobs[0]['steps']),'Required audit missing')
    existing=pc.release()
    if existing and not existing['draft']:
        check(existing['target_commitish']==rev and any(a['name']=='cache-manifest.json' for a in existing['assets']),
              'Unexpected release')
        print('Already published',existing['html_url'])
        return
    pc.publish_checked(rev)

if __name__=='__main__':
    if sys.argv[1:]==['inspect']:
        mode=inspect()
        with open(os.environ['GITHUB_OUTPUT'],'a') as f:print('mode='+mode,file=f)
    elif sys.argv[1:]==['release']:release()
    else:raise ValueError('Unknown operation')
