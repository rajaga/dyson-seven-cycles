'use strict'
// Replay each input as a stand-alone query using the same engine for a size.
// No cycle data is passed to the engine.
const {orbit,engine}=require('./direct.cjs')
const assert=require('node:assert/strict')
const fs=require('node:fs')
for(let n of process.argv.slice(2).length?process.argv.slice(2):[5,12]){
 const maps=engine()
 const {cycles}=JSON.parse(fs.readFileSync(require('node:path').join(__dirname,'cycles-'+n+'.json'),'utf8'))
 let calls=0
 for(let row of cycles)for(let p of row){
  assert.deepEqual(orbit(p,maps),row)
  calls++
 }
 console.log('All input positions passed',n,calls)
}
