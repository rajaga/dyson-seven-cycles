"""Build a private Lean checkpoint from the supplied .lean sources.
Run via python3 verify.py on a machine with the pinned toolchain installed.
"""
import sys,subprocess,hashlib,tempfile,json,re,os
from pathlib import Path
root=Path(__file__).resolve().parent
logs=root/'evidence'
logs.mkdir(exist_ok=True)
def write(name,s):
    (logs/name).write_text(s,encoding='utf8')
def dump(name,obj):
    write(name,json.dumps(obj,sort_keys=True,indent=2)+'\n')
files={p.stem:p for p in root.glob('*.lean') if p.stem!='Audit'}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
hashes={p.name:digest(p) for p in [*files.values(),root/'lean-toolchain']}
texts={m:p.read_text(encoding='utf-8') for m,p in files.items()}
parts=['import Std\n\n']
names=[]
done=[]
while len(done)!=len(files):
    ready=[m for m in sorted(files) if m not in done and
           set(re.findall(r'^import (\w+)',texts[m],re.M))<={'Std',*done}]
    if not ready:raise SystemExit('Imports are cyclic or missing')
    for m in ready:
        ns=[]
        lines=[]
        for line in texts[m].splitlines():
            if line.startswith(('import ','#print axioms ')):continue
            if re.search(r'\b(unsafe|sorry|admit|native_decide|axiom|implemented_by|extern)\b',line):
                raise SystemExit('Review '+m+': '+line)
            if line.startswith('namespace '):ns.append(line.split()[1])
            if line.startswith('end '):ns.pop()
            h=re.match(r'^(?:noncomputable )?(?:abbrev|theorem|def) ([\w.]+)',line)
            if h:names.append('.'.join(ns+[h[1]]))
            lines.append(line)
        if ns:raise SystemExit('Unclosed namespace '+m)
        done.append(m)
        parts.append('-- From '+m+'.lean\n'+'\n'.join(lines)+'\n')
if len(names)!=len(set(names)):raise SystemExit('Duplicate declaration')
audit='\n'.join('#print axioms '+n for n in names)+'\n'
imports='\n'.join('import '+m for m in done)+'\n'
(root/'Audit.lean').write_text(imports+audit,encoding='utf8')
dump('sources.json',hashes)
dump('order.json',done)
with tempfile.TemporaryDirectory(prefix='dyson-') as d:
    stage=Path(d)
    (stage/'lean-toolchain').write_bytes((root/'lean-toolchain').read_bytes())
    src=stage/'Full.lean'
    src.write_text('\n'.join(parts)+audit,encoding='utf8')
    write('bundle.sha256',digest(src)+'  Full.lean\n')
    def run(name,args):
        r=subprocess.run(['lean',*args],cwd=stage,env=dict(os.environ,LEAN_PATH=str(stage)),
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf8')
        write(name+'.log',r.stdout)
        if r.returncode or re.search(r'warning:|error[:(]|sorryAx',r.stdout):
            raise SystemExit(r.stdout[:1800])
        return r.stdout
    v=run('version',['--version'])
    if '4.37.0-rc2' not in v: raise SystemExit(v)
    print('Checking',len(done),'source modules,',len(names),'declarations',flush=True)
    out=run('Full',['-j2','-s','65536','Full.lean'])
    found=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",out)
    if [n for n,x in found]!=names:raise SystemExit('Ledger incomplete')
    ledger={n:sorted(x.replace(',',' ').split()) for n,x in found}
    for n,x in ledger.items():
        if set(x)-{'propext','Classical.choice','Quot.sound'}:raise SystemExit(n)
    for p,h in hashes.items():
        if digest(root/p)!=h:raise SystemExit('Source changed during check')
    dump('ledger.json',ledger)
    print('PASS',len(ledger),'audited declarations from',len(done),'files')
