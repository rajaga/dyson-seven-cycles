// Observe the actual pairing map, without running a partition search.
const {engine}=require('./direct.cjs')
const assert=require('node:assert/strict')
const fs=require('node:fs'),path=require('node:path')
const read=file=>fs.readFileSync(path.join(__dirname,'..',file),'utf8')
const tex=read('paper/main.tex'),lean=read('lean/Wiring.lean')
const tables=tex.split('\\section{Pairings for the final rows}').at(-1).split('\\begin{tabular}').slice(1)
assert.equal(tables.length,2)
let seen=[]
engine((k,route,pool,next,start)=>{
 const rows=k===2?[0,2,3,4]:[1,3,4,5]
 // In Wiring.lean each signed copy is listed target first, then rows.
 // Expand C in B,A order before moving letters into their stable positions.
 const name=k===2?'secondMap':'firstMap'
 const list=lean.split('def '+name+' ')[1].split('([')[1].split(']')[0].split(',').map(Number)
 let indices=new Map(),pairs=[]
 for(const [word,sides] of pool)for(const side of sides)for(const x of side){
  const [r,t,q]=route[x.idx].address
  const name=r===-1?'T.'+(q-start+1):'H.'+(rows.indexOf(r)+1)+'.'+(q+1)
  indices.set(x.idx+x.a,name+'['+(x.a||'1')+']')
 }
 const keys=[...indices.keys()].sort((a,b)=>parseInt(a)-parseInt(b) ||
  (a<b?1:a>b?-1:0))
 assert.equal(list.length,keys.length)
 keys.forEach((key,i)=>{
  const y=next.get(key)
  assert.equal(keys[list[i]],y.idx+y.a,'Lean wiring '+name+' at '+i)
 })
 for(const [word,[pos,neg]] of pool)for(const x of pos){
  const y=next.get(x.idx+x.a)
  assert(neg.includes(y))
  assert.equal(next.get(y.idx+y.a),x)
  pairs.push([word.slice(1)+'z_'+word[0],indices.get(x.idx+x.a),indices.get(y.idx+y.a)])
 }
 const rowsTex=tables[k===2?1:0].split('\\end{tabular}')[0]
 const actual=[...rowsTex.matchAll(/\$([AB]+z_\d)\$\s*&\s*\\texttt\{([^}]+)\}\s*&\s*\\texttt\{([^}]+)\}/g)].map(m=>m.slice(1))
 assert.equal(pairs.length,k===2?17:16)
 assert.equal(actual.length,pairs.length)
 const diff=(a,b)=>a.filter(r=>!b.some(t=>t.join()===r.join()))
 console.log('T'+k,'missing',diff(pairs,actual),'extra',diff(actual,pairs))
 seen.push(diff(pairs,actual).length)
})
assert.deepEqual(seen,[0,0,0])
console.log('PASS Appendix A: 16 + 17 + 16 pairs agree with direct.cjs and Wiring.lean maps')
