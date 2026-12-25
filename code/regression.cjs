'use strict'
const assert = require('node:assert/strict')
const {markedZero} = require('./direct.cjs')
const read = path => JSON.parse(require('node:fs').readFileSync(path, 'utf8'))

// Regression: cancelling the selected positive part 1 makes the spectator
// charge negative, which cancels the mark on the zero part.
const x = [[[1,0],[],[]],[[],[],[]],0]
const y = [[[],[],[]],[[[1]],[],[]],0]
assert.deepEqual(markedZero(-1,0,x), [0,y])
assert.deepEqual(markedZero(-1,0,y), [0,x])
const sets = [[],[1],[2],[2,1]]
let count = 0
for (let h=-4;h<=4;h++){
 for (const a of sets) for (const c of sets) for (const d of sets)
 for (const z of [0,1]) for (const u of [[[],[],[]],[[[1]],[],[]],[[],[[1]],[]],[[],[],[[2]]]]){
  const q = h+a.length+z-c.length
  for(let m=0;m<Math.abs(q);m++){
   const obj = [[z?[...a,0]:a,c,d],u,m]
   const [s,v] = markedZero(h,0,obj)
   if(!s){
    const [[p,r],,j] = v
    assert(j>=0 && j<Math.abs(h+p.length-r.length))
   }
   assert.deepEqual(markedZero(h,s,v),[0,obj])
   count++
  }
 }
 assert.deepEqual(markedZero(h,...markedZero(h,1,null)),[1,null])
}
console.log('Marked-zero checks passed:',count,'forward and 9 reverse inputs')
if(process.argv.length===4){
 const a=read(process.argv[2]), b=read(process.argv[3])
 delete a.stats
 delete b.stats
 assert.deepEqual(a,b)
 console.log('All witnesses and cycles identical at N =',a.N)
}
