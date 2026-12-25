"""Rebuild exactly the adjacent Lean sources in an empty temporary directory."""
import hashlib, json, os, re, shutil, subprocess, tempfile, time
from pathlib import Path
root = Path(__file__).resolve().parent
evidence = root/'evidence'
evidence.mkdir(exist_ok=True)
inputs = sorted(root.glob('*.lean'))+[root/'lean-toolchain']
sources = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}
def save(name, data):
    (evidence/name).write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')
save('sources.json',sources)
with tempfile.TemporaryDirectory(prefix='seven-') as tmp:
    stage = Path(tmp)
    for p in inputs:
        shutil.copyfile(p,stage/p.name)
    env = dict(os.environ, LEAN_PATH=str(stage))
    def run(name,*args):
        start=time.monotonic()
        result = subprocess.run(['lean',*args],cwd=stage,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf-8')
        (evidence/(name+'.log')).write_text(result.stdout,encoding='utf-8')
        print(name,result.returncode,round(time.monotonic()-start,2),flush=True)
        if result.returncode or re.search(r'warning:|error[:(]|sorryAx',result.stdout):
            raise SystemExit(result.stdout[:2000])
        return result.stdout
    version = run('version','--version')
    if '4.37.0-rc2' not in version: raise SystemExit(version)
    mods={p.stem for p in inputs if p.suffix=='.lean'}
    deps={}
    for m in mods:
        src=(stage/(m+'.lean')).read_text(encoding='utf8')
        if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',src):
            raise SystemExit('Review '+m)
        deps[m]=set(re.findall(r'^import (\w+)',src,re.M))-{'Std'}
    done=set()
    while done!=mods:
        ready=sorted(m for m in mods-done if deps[m]<=done)
        if not ready: raise SystemExit('unresolved imports')
        for m in ready:
            out=run(m,'-j2','-o',m+'.olean',m+'.lean')
            done.add(m)
            if m=='Audit': audit=out
    expected=re.findall(r'^#print axioms (\S+)',(stage/'Audit.lean').read_text(),re.M)
    matches=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",audit)
    if [x for x,y in matches]!=expected or len(set(expected))!=len(expected):
        raise SystemExit('audit coverage mismatch')
    ledger={x:sorted(y.replace(',',' ').split()) for x,y in matches}
    for x,ax in ledger.items():
        if set(ax)-{'Classical.choice','Quot.sound','propext'}: raise SystemExit(x)
    if sources!={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}:
        raise SystemExit('source changed during build')
    save('ledger.json',ledger)
    print('PASS',len(done),'modules including Audit,',len(ledger),'declarations')
