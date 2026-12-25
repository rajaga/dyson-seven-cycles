"""Check the delivered proof package, then replay its source and regression tests."""
from pathlib import Path
from hashlib import sha256
import json,re,subprocess,sys,tempfile,shutil
base=Path(__file__).resolve().parent
lean=base/'lean'
ev=lean/'evidence'
def demand(ok,msg):
    if not ok: raise SystemExit(msg)
def read(f): return f.read_text(encoding='utf-8')
def manifest(folder):
    entries=set()
    for line in read(folder/'SHA256SUMS').splitlines():
        h,n=line.split('  ',1)
        p=(folder/n).resolve()
        demand(p.is_relative_to(folder) and p.relative_to(folder).as_posix()==n
               and n not in entries and n!='SHA256SUMS','Unexpected file '+n)
        demand(sha256(p.read_bytes()).hexdigest()==h,'Digest mismatch '+str(p.relative_to(base)))
        entries.add(n)
    return entries
def integrity():
    files=manifest(base)
    demand({'lean/SHA256SUMS','lean/evidence/bundle.sha256','paper/main.tex',
            'paper/main.pdf','code/appendix.cjs','code/direct.cjs','check.py',
            'code/verify.py','code/regression.cjs','code/single.cjs',
            'code/cycles-5.json','code/cycles-12.json','code/cycles-19.json'} <= files,
           'Incomplete release manifest')
    if '--strict' in sys.argv:
        disk={p.relative_to(base).as_posix() for p in base.rglob('*')
              if p.is_file() or p.is_symlink()}
        delta=(files | {'SHA256SUMS'}) ^ disk
        demand(not delta,'Release tree differs from manifest: '+', '.join(sorted(delta)))
        print('Strict disk coverage PASS',len(disk),'files')
    inner=manifest(lean)
    demand({'lean/'+n for n in inner}=={n for n in files if n.startswith('lean/') and n!='lean/SHA256SUMS'},
           'Inner manifest coverage')
    ledger=json.loads(read(ev/'ledger.json'))
    order=json.loads(read(ev/'order.json'))
    sources=json.loads(read(ev/'sources.json'))
    demand({m+'.lean' for m in order}|{'lean-toolchain'}==set(sources),'Source coverage')
    demand(len(order)==144 and len(set(order))==144,'Module count')
    counted=set()
    prior={'Std'}
    for m in order:
        src=read(lean/(m+'.lean'))
        demand(set(re.findall('^import (\\w+)',src,re.M))<=prior,'Import order '+m)
        prior.add(m)
        ns=[]
        for l in src.splitlines():
            if l.startswith('namespace '): ns.append(l.split()[1])
            if l.startswith('end '): ns.pop()
            a=re.match(r'^(?:noncomputable )?(?:def|abbrev|theorem) ([\w.]+)',l)
            if a: counted.add('.'.join(ns+[a[1]]))
        demand(not ns,'Namespace mismatch '+m)
    for f,h in sources.items():
        demand(sha256((lean/f).read_bytes()).hexdigest()==h,'Source digest '+f)
    mod=base/'module-replay'
    demand(ledger==json.loads(read(mod/'ledger.json')),'Module ledger')
    demand(read(mod/'version.log')==read(ev/'version.log'),'Version')
    auditHash=sha256((lean/'Audit.lean').read_bytes()).hexdigest()
    demand(json.loads(read(mod/'sources.json'))=={**sources,'Audit.lean':auditHash},'Module sources')
    log=read(ev/'Full.log')
    demand(read(mod/'Audit.log').strip()==log.strip(),'Axiom output differs')
    demand('PASS 145 modules including Audit, 1921 declarations' in read(mod/'build.log'),'Module build')
    rows=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
    names=re.findall(r'^#print axioms (\S+)',read(lean/'Audit.lean'),re.M)
    demand([n for n,_ in rows]==names and len(names)==len(counted)==1921,'Log coverage')
    demand(counted==set(names)==set(ledger),'Audit coverage')
    # Reproduce the virtual Full.lean input of lean/verify.py without running Lean.
    parts=['import Std\n\n']
    for m in order:
        body=[s for s in read(lean/(m+'.lean')).splitlines()
              if not s.startswith(('import ','#print axioms '))]
        parts.append('-- From '+m+'.lean\n'+'\n'.join(body)+'\n')
    audit=''.join('#print axioms '+n+'\n' for n in names)
    demand(read(lean/'Audit.lean')==''.join('import '+m+'\n' for m in order)+audit,'Audit source')
    digest=sha256(('\n'.join(parts)+audit).encode('utf8')).hexdigest()
    demand(read(ev/'bundle.sha256')==digest+'  Full.lean\n','Combined source digest')
    for n,s in rows:
        axioms=sorted(s.replace(',',' ').split())
        demand(ledger[n]==axioms and set(axioms)<={'propext','Quot.sound','Classical.choice'},n)
    for n in ['sevenCycle','rankAt','compose','equidistribution','rankBijection','sameOrbit','exactlyOnce','distinct']:
        print(n,ledger['Seven.Dyson.'+n])
    print('Integrity PASS',len(files),'files,',len(order),'source modules,',len(ledger),'audits',flush=True)
    return ledger
def main():
    expected=integrity()
    if '--integrity-only' in sys.argv:return
    subprocess.run(['node','appendix.cjs'],cwd=base/'code',check=True)
    with tempfile.TemporaryDirectory(prefix='rank-review-') as td:
        tmp=Path(td)
        for p in lean.iterdir():
            if p.is_file():shutil.copyfile(p,tmp/p.name)
        run='replay.py' if '--modules' in sys.argv else 'verify.py'
        subprocess.run([sys.executable,'-B',run],cwd=tmp,check=True)
        demand(json.loads(read(tmp/'evidence'/'ledger.json'))==expected,'Replay ledger mismatch')
        for n in ['sources.json','order.json','bundle.sha256']:
            if run=='verify.py':demand(read(tmp/'evidence'/n)==read(ev/n),'Changed '+n)
    for args in [[sys.executable,'-B','verify.py'],['node','regression.cjs'],['node','single.cjs','5','12','19']]:
        subprocess.run(args,cwd=base/'code',check=True)
    print('Replay PASS')
if __name__=='__main__':main()
