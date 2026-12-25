from pathlib import Path
import hashlib,json,re,zipfile
d=Path(__file__).resolve().parent
ev=d/'evidence'
names=json.loads((ev/'ledger.json').read_text())
log=(ev/'Full.log').read_text()
assert not re.search('sorryAx|error[:(]|warning:',log)
assert len(names)==len(re.findall('^#print axioms ',(d/'Audit.lean').read_text(),re.M))
assert all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in names.values())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
hashes=json.loads((ev/'sources.json').read_text())
assert all(sha(d/n)==s for n,s in hashes.items())
files=[d/n for n in [*hashes,'Audit.lean','README.md','verify.py','replay.py','package.py']]
files.extend(ev/n for n in ['Full.log','version.log','sources.json','ledger.json','order.json','bundle.sha256'])
sums=''.join(sha(p)+'  '+p.relative_to(d).as_posix()+'\n' for p in sorted(files))
p=d.parent/('Paper-III-private-DysonSeven-'+str(len(names))+'.zip')
with zipfile.ZipFile(p,'w',compression=zipfile.ZIP_DEFLATED) as z:
 for f in files:z.write(f,f.relative_to(d).as_posix())
 z.writestr('SHA256SUMS',sums)
with zipfile.ZipFile(p) as z:
 assert z.testzip() is None
 for line in sums.splitlines():
  h,n=line.split('  ')
  assert h==hashlib.sha256(z.read(n)).hexdigest()
print(p.name,sha(p))
