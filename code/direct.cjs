'use strict';
// Each matching takes (side,object), returning [side,object].
// Pairs on the same side are allowed. All arrays are treated as immutable.
const stats={},hit=k=>stats[k]=(stats[k]||0)+1
function ok(x,msg='invariant'){if(!x)throw Error(msg)}
const key=JSON.stringify, eq=(x,y)=>key(x)===key(y), sum=a=>a.reduce((x,y)=>x+y,0),
 range=n=>Array.from({length:n},(_,i)=>i), mod=(a,d=7)=>(a%d+d)%d,
 B=n=>n*(n-1)/2, par=n=>mod(n,2)?-1:1, g=i=>i*(7-i)/2,
 desc=a=>a.slice().sort((a,b)=>b-a), conj=p=>range(p[0]||0).map(i=>p.filter(x=>x>i).length),
 rank=p=>(p[0]||0)-p.length, set=(a,i,v)=>a.map((x,j)=>j===i?v:x)
const iso=(f,h)=>(s,x)=>[1-s,(s?h:f)(x)], id=iso(x=>x,x=>x),
 rev=f=>(s,x)=>{let [t,y]=f(1-s,x);return [1-t,y]}
function seq(...fs){return (s,x)=>{
 let i=s?fs.length-1:0
 while(i>=0&&i<fs.length){let [t,y]=fs[i](s,x);x=y;i+=t?1:-1;s=1-t}
 return [1-s,x]
}}
const at=(i,f)=>(s,x)=>{let [t,y]=f(s,x[i]);return [t,set(x,i,y)]},
 prod=(...fs)=>seq(...fs.map((f,i)=>at(i,f))),
 zero=f=>(s,x)=>{ok(!s);return [0,f(x)]},
 box=iso(x=>[x],x=>x[0])
function toggle([d,p]){
 let m=Math.min(d.at(-1)??Infinity,p.at(-1)??Infinity)
 if(!isFinite(m))return null
 return d.includes(m)?[d.slice(0,-1),desc([...p,m])]:[desc([...d,m]),p.slice(0,-1)]
}
// Jacobi product [nonnegative,positive,neutral] to integer.
function rect(j,p,d){
 let u=Math.max(j,0),v=u-j
 while((p[u]||0)>v){u++;v++}
 return [range(u).map(i=>u-1-i+(p[i]||0)-v),
 range(v).map(i=>v-i+(conj(p.slice(u))[i]||0)),d]
}
function jac(s,x){
 hit('Jacobi')
 if(s)return [0,rect(x,[],[])]
 let [a,b,d]=x,u=a.length,v=b.length,j=u-v,
 p=a.map((h,i)=>h-u+1+i+v).concat(conj(b.map((h,i)=>h-v+i))).filter(Boolean)
 let t=toggle([d,p])
 return t?[0,rect(j,t[1],t[0])]:[1,j]
}
// E to m, exponent m(3m-1)/2.
const pent=seq(iso(d=>[1,2,0].map(r=>d.filter(x=>x%3===r).map(x=>Math.floor(x/3)+(r===2?1:0))),
 ([a,b,d])=>desc([...a.map(i=>3*i+1),...b.map(i=>3*i-1),...d.map(i=>3*i)])),jac)
function up(p,m){return [p.length+m+1,...p.map(x=>x-1).filter(Boolean)]}
function down([M,...p],m){return range(M-m-1).map(i=>(p[i]||0)+1)}
// G_m to the one-sided tail, starting at index 1.
function tail(m,s,x){
 hit('Dyson')
 if(!s)return [1,[1,down(x,m)]]
 let [n,p]=x,h=m+3*n
 return rank(p)>=h?[1,[n+1,down(p,h)]]:n===1?[0,up(p,m)]:[1,[n-1,up(p,h-3)]]
}
// Cutoff to nonnegative indices, including bilateral cancellation.
function cutoff(a,s,x){
 if(a>=0){
  if(!s)return [1,[0,x]]
  let [n,p]=x
  if(!n)return rank(p)<=a?[0,p]:tail(a+1,0,p)
  let [t,y]=tail(a+1,1,x)
  return [1,t?y:[0,y]]
 }
 function bilateral([n,p]){
  let z=2*a+1
  if(z%3===0)return [-n-z/3,p]
  let e=mod(z,6)===1?1:-1,d=(z-e)/6
  // m=-e(n+d)
  let [b,v]=pent(1,-e*(n+d))
  while(!b){let r=toggle([v,p]);ok(r);p=r[1];[b,v]=pent(0,r[0])}
  return [-e*v-d,p]
 }
 if(!s){let [n,p]=tail(-a,0,conj(x))[1];x=[-n,p]}
 for(;;){
  x=bilateral(x)
  if(x[0]>=0)return [1,x]
  let [t,y]=tail(-a,1,[-x[0],x[1]])
  if(!t)return [0,conj(y)]
  x=[-y[0],y[1]]
 }
}
// list inverse of a positive-leading unit. Left data [unit,list].
const remove=empty=>(s,x)=>{
 hit('list')
 if(s)return [0,[empty,[]]]
 let [a,l]=x
 if(!eq(a,empty))return [0,[empty,[a,...l]]]
 return l.length?[0,[l[0],l.slice(1)]]:[1,null]
}
const emp=[[],[],[]], ex=[emp,[],[],[]], Eremove=remove([])
const pair3=seq(iso(([d,u])=>d.map((x,i)=>[x,u[i]]),a=>[a.map(x=>x[0]),a.map(x=>x[1])]),
 prod(Eremove,Eremove,Eremove),iso(()=>null,()=>[null,null,null]))
const inverse=c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()
function norm(word){
 let a=[...word],f=[]
 for(let i=0;i<a.length;i++){
  let c=a[i];if(!'XYZE'.includes(c))continue
  let j=a.indexOf(inverse(c));if(j<0)continue
  let r=remove(c==='E'?[]:ex),n=a.length
  f.push(((i,j,n,r)=>(s,x)=>{
    let [t,y]=r(s,s?null:[x[i],x[j]])
    if(t)return [1,x.filter((_,k)=>k!==i&&k!==j)]
    let h=0
    return [0,range(n).map(k=>k===i?y[0]:k===j?y[1]:s?x[h++]:x[k])]
  })(i,j,n,r))
  a[i]=a[j]='';a=a.filter(Boolean);i=-1
 }
 let order=range(a.length).sort((i,j)=>a[i]<a[j]?-1:a[i]>a[j]?1:0)
 f.push(iso(x=>order.map(i=>x[i]),x=>order.map((_,i)=>x[order.indexOf(i)])))
 return [a.sort().join(''),seq(...f)]
}
// A circuit is a signed list of words with a mate function [port,slots].
const link=(ports,mate)=>({ports,mate})
// Only cache previously traversed directions. The reverse must be computed.
function cached(L){
 if(process.argv.includes('--uncached'))return L
 const cache=new Map()
 return link(L.ports,x=>{
  let k=key(x)
  if(cache.has(k)){hit('reused');return cache.get(k)}
  let y=L.mate(x)
  if(cache.size>=20000)cache.clear()
  cache.set(k,y)
  return y
 })
}
function scale(L,sign=1,w=''){
 return link(L.ports.map(([s,v])=>[s*sign,w+v]),([i,x])=>{
  let [j,y]=L.mate([i,x.slice(w.length)])
  return [j,x.slice(0,w.length).concat(y)]
 })
}
const copies=(n,L,w='')=>range(Math.abs(n)).map(()=>scale(L,Math.sign(n),w))
function net(name,out,links){
 let pool=new Map(),next=[],ports=[],base=[]
 for(let [l,L] of [{ports:out},...links].entries()){
  base.push(ports.length)
  L.ports.forEach(([s,w],i)=>{
   let [k,f]=norm(w),j=ports.length
   ports.push({l,i,f})
   if(!pool.has(k))pool.set(k,[[],[]])
   pool.get(k)[+(s*(l?1:-1)<0)].push(j)
  })
 }
 for(let [k,[a,b]] of pool){
  ok(a.length===b.length,name+' unbalanced template '+k+' '+a.length+' '+b.length)
  a.forEach((i,h)=>{next[i]=b[h];next[b[h]]=i})
 }
 return link(out,([i,x])=>{
  hit(name)
  for(;;){
   let [s,y]=ports[i].f(0,x)
   if(s){i=next[i];[s,y]=ports[i].f(1,y);ok(!s)}
   let p=ports[i]
   if(!p.l)return [p.i,y]
   let [j,z]=links[p.l-1].mate([p.i,y]);i=base[p.l]+j;x=z
  }
 })
}
// Oriented steps: [total mark] <-> [slot, local mark].
function marks(ch,s,x){
 let total=sum(ch),start=0,edge,all=[]
 for(let [i,c] of ch.entries()){
  for(let m=0;m<Math.abs(c);m++){
   let e=start+(c>0?m:-1-m)
   if(s&&i===x[0]&&m===x[1])edge=e
   all.push([e,c>0?1:-1,i,m])
  }
  start+=c
 }
 if(!s)edge=total>0?x:-1-x
 let a=all.filter(r=>r[0]===edge),p=a.filter(r=>r[1]>0),n=a.filter(r=>r[1]<0)
 if(!s)return [1,(total>0?p:n).at(-1).slice(2)]
 let u=ch[x[0]]>0?p:n,v=u===p?n:p,h=u.findIndex(r=>r[2]===x[0]&&r[3]===x[1])
 ok(h>=0)
 return v[h]?[1,v[h].slice(2)]:[0,edge>=0?edge:-1-edge]
}

// W raw [l,p,j,u] with u three E(t) inverse lists.
const blank=()=>[[],[],[]]
function wshift(k,s,[l,p,j,u]){
 hit('W shift')
 if(s){l+=3;j-=7}
 for(;;){
  let [t,y]=cutoff(k+7*(l-3*s),0,p)
  if(!t)return [s,[l-3*s,y,j+7*s,u]]
  let [n,v]=y
  if(s&&n<7){
   let r=1-2*(7-n)-j;l+=j-r;j=r
  }else{n+=s?-7:7;s=1-s}
  ;[t,p]=cutoff(k+7*(l-3*s),1,[n,v])
  while(t){
   ;[n,v]=p
   if(s&&n<7){let r=1-2*(7-n)-j;l+=j-r;j=r}
   else{n+=s?-7:7;s=1-s}
   ;[t,p]=cutoff(k+7*(l-3*s),1,[n,v])
  }
  return [s,[l-3*s,p,j+7*s,u]]
 }
}
// W at a node: positive l expansion, retaining negative cutoffs.
function sample(k,b){
 const expand=(s,x)=>{
  let [l,p,j,u]=x
  if(l<0)return [1-s,x]
  let [t,y]=cutoff(k+7*l,s,p);return [t,[l,y,j,u]]
 }
 const J=(s,x)=>x[0]<0||x[1][0]>b?[1-s,x]:at(2,rev(jac))(s,x)
 const erase=(s,x)=>{
  if(s){let [p,d,u]=x,[a,c,e]=d
   return [0,[0,[b,p],[desc([...a.map(i=>i+b),...range(b).filter(i=>!c.includes(b-i))]),c.filter(i=>i>b).map(i=>i-b),e],u]]}
  let [l,v,j,u]=x
  if(l<0||v[0]>b)return [0,[l,v,2*b+1-j,u]]
  let [n,p]=v,[a,c,e]=j
  const change=(h,r)=>[0,[h,v,[r,c,e],u]]
  if(a.includes(n))return change(l+1,a.filter(i=>i!==n))
  if(l)return change(l-1,desc([...a,n]))
  if(n!==b)return change(0,a.includes(b)?a.filter(i=>i!==b):desc([...a,b]))
  return [1,[p,[a.filter(i=>i>b).map(i=>i-b),desc([...range(b).filter(i=>!a.includes(i)).map(i=>b-i),...c.map(i=>i+b)]),e],u]]
 }
 return seq(expand,J,erase,iso(([p,d,u])=>[p,[d,u]],([p,[d,u]])=>[p,d,u]),at(1,pair3),iso(x=>x[0],p=>[p,null]))
}
// Marked J at zero, possibly with spectator charge h.
// [Jacobi product, u, mark] -> null
function markedZero(h,s,x){
 if(s)x=[[[0],[],[]],blank(),0]
 let [[a,c,d],u,m]=x,z=+a.includes(0),other=a.length-c.length-z+h
 for(;;){
  let [t,v]=s?[1,[0,0]]:marks([z,other],0,m);ok(t)
  for(;;){
   if(s){s=0;v=[0,0]}else if(v[0]){
    a=z?a.slice(0,-1):[...a,0];z=1-z
   }else{
    let [r,w]=pair3(0,[[a.slice(0,-1),c,d],u])
    if(r)return [1,null]
    ;[[a,c,d],u]=w;a=[...a,0]
    // After specializing at 1, list transfer can change spectator charge.
    other=a.length-c.length-z+h
    // After specializing at 1, list transfer can change spectator charge.
    other=a.length-c.length-z+h
   }
   ;[t,v]=marks([z,other],1,v)
   if(!t)return [0,[[a,c,d],u,v]]
  }
 }
}
// Marked raw W -> -S. S objects [l,p] carry the cutoff sign.
function markW(k){
 const split=(s,[l,p,j,u,m,kind])=>{
  if(!s)return [1,[l,p,j,u,m,+(l>=0)]]
  if(l>=0&&rank(p)>k+7*l)return [1,[l,p,j,u,m,1-kind]]
  return [0,[l,p,j,u,m]]
 }
 const end=(s,x)=>{
  if(s){let [l,p]=x;return [0,[l,p,...markedZero(l,1,null)[1],0]]}
  let [l,p,j,u,m,kind]=x
  if(kind){
   let [a,c,d]=j
   if(a.includes(0))return [0,[l+1,p,[a.slice(0,-1),c,d],u,m,1]]
   if(l)return [0,[l-1,p,[[...a,0],c,d],u,m,1]]
   return [0,[0,p,[c,a,d],u,m,1]]
  }
  let [t,y]=markedZero(l,0,[j,u,m])
  return t?[1,[l,p]]:[0,[l,p,...y,0]]
 }
 return seq(split,at(2,rev(jac)),end)
}
// Normalized j(t^a x) factor data [integer, three lists].
const charge=([j])=>j
const Xname=a=>'0XYZZYX'[mod(a)]
function evalJ(a,marked=false){
 let r=mod(a),d=(a-r)/7,e=r>3?-1:1
 // j+d is reflected by negation if r>3.
 const convert=seq(at(0,rev(jac)),iso(([p,u])=>[p,...u],([p,...u])=>[p,u]))
 if(!marked){
  if(!r)return zero(([j,u])=>[1-2*d-j,u])
  return seq(iso(([j,u])=>[e*(j+d),u],([j,u])=>[e*j-d,u]),convert)
 }
 ok(a===0)
 return seq(at(0,rev(jac)),(s,x)=>markedZero(0,s,x))
}
// Evaluate an unmarked product with fixed spectators at b.
// theta term {s,w,as} has data [spectators, factors].
function evaluation(legs,b){
 let ports=[],map=[],steps=[]
 legs.forEach(({s,w,as},i)=>{
  let a=as.map(h=>h-b),z=a.findIndex(h=>!mod(h))
  if(z>=0){steps.push(at(1,at(z,evalJ(a[z]))));return}
  let h=ports.length;map.push(i)
  ports.push([s*par(sum(a.map(x=>Math.floor(x/7)))),w+a.map(Xname).join('')])
  steps.push(seq(at(1,prod(...a.map(x=>evalJ(x)))),iso(([p,v])=>[h,p.concat(v)],([,x])=>[x.slice(0,w.length),x.slice(w.length)])))
 })
 return {ports,step:(s,[i,x])=>{
  let j=s?map[i]:i,[t,y]=steps[j](s,s?[i,x]:x)
  return t?[1,y]:[0,[j,y]]
 }}
}
function close(f,m){return x=>{
 let [s,y]=f(0,x)
 while(s){y=m(y);[s,y]=f(1,y)}
 return y
}}
const degree=([,v])=>sum(v.map(charge))
const translate=([p,v],n)=>[p,v.map(([j,u])=>[j+n,u])]
// Descent §2. Extra W leg (index -1) is represented at its anchor,
// with actual charge carried separately.
function descent(legs,nodes,H,k=null){
 let d=nodes.length,m=Math.floor((sum(nodes)-H)/7)+1,delta=H+7*m-sum(nodes)
 ok(delta>0&&delta<7)
 function folding(l){
  let n=Math.floor((l-m)/d)
  return seq(...range(Math.abs(n)).map(()=>n>0?wstep:rev(wstep)))
 }
 const wstep=(s,x)=>{
  const result=wshift(k,s,x)
  if(process.argv.includes('--audit')){
   const [l,p,j,u]=x,[t,y]=result,[r,q,i,v]=y,L=l+j-4*s
   ok(eq(wshift(k,t,y),[s,x]),'shift inverse')
   ok(eq(u,v)&&rank(q)<=k+7*r&&r+i===L+4*t&&par(i-t)===-par(j-s),'shift sign/charge')
   ok(sum(q)+7*B(i)-sum(p)-7*B(j)===(t-s)*7*(11+k+7*L),'shift weight')
   hit('shift audit')
  }
  return result
 }
 const unpack=(s,[i,l,x])=>{
  if(i!==-1)return [1-s,[i,l,x]]
  let [t,y]=folding(l)(s,x)
  return [t,[i,l,y]]
 }
 let mates=nodes.map(b=>{
  let {ports,step}=evaluation(legs,b),W=k!==null?sample(k,b):null
  if(W)ports.push([1,String(mod(5-(k-3)*b+2*b*b))])
  let n=net('node'+d,ports,[])
  const f=(s,[i,l,x])=>{
   if(s){x=l;i=i===ports.length-1&&W?-1:i}
   if(i===-1){
    let [t,y]=W(s,s?x[0]:x)
    return t?[1,[ports.length-1,[y]]]:[0,[-1,y[0]+y[2],y]]
   }
   let [t,[j,y]]=step(s,[i,x])
   return t?[1,[j,y]]:[0,[j,degree(y),y]]
  }
  return close(seq(unpack,f),n.mate)
 })
 function move([i,l,x],n){return [i,l+n*d,i===-1?x:translate(x,n)]}
 function match(v){
  hit('descent'+d)
  let n=Math.floor((v[1]-m)/d),r=v[1]-n*d,b=nodes[r-m]
  v=move(v,-n)
  for(;;){
   v=mates[r-m](v)
   if(v[1]===r)return move(v,n)
   // Check strict slope inequality in units of q-weight.
   let l=v[1],dir=Math.sign(l-r),diff=0
   for(let j=Math.min(l,r);j<Math.max(l,r);j++){
    let u=mod(j-m,d),a=nodes[u],c=nodes[u+1]??nodes[0]+7
    diff+=dir*(7*(a-b+7*Math.floor((j-m)/d))+delta*(c-a))
   }
   ok(diff>0,'height')
   v=match(v)
  }
 }
 return close(rev(unpack),match)
}

// Evaluate the mark of one factor. Nonzero-index marks retain
// the integer and its oriented step, not merely a multiplicity.
const Mname=a=>'0UVWWVU'[mod(a)]
function localMark(a){
 let d=Math.floor(a/7),e=mod(a)>3?-1:1
 if(!a)return {terms:[[-1,'']],step:seq(evalJ(0,true),iso(()=>[0,[]],()=>null))}
 ok(mod(a))
 let terms=[[e,Mname(a)],...range(Math.abs(d)).map(()=>[-Math.sign(d),Xname(a)])]
 const split=(s,x)=>{
  let j,u,m,n,v
  if(s){
   let [i,[y]]=x
   if(i===0){[n,u,m]=y;v=[0,m]}
   else{[n,u]=y;v=[1,i-1]}
   j=e*n-d
  }else{[j,u,m]=x;n=e*(j+d);v=m}
  let [t,r]=marks([e*n,-d],s,v)
  if(!t)return [0,[j,u,r]]
  return r[0]?[1,[r[1]+1,[[n,u]]]]:[1,[0,[[n,u,r[1]]]]]
 }
 return {terms,step:seq(split,(s,x)=>x[0]?at(1,at(0,evalJ(1)))(s,x):[1-s,x])}
}
function derivative(legs,nodes,H,k=null){
 let match=descent(legs,nodes,H,k),ports=[],routes=[],back=[]
 legs.forEach(({as,s,w},i)=>{
  routes[i]=as.map((a,h)=>{
   let z=as.findIndex((v,j)=>j!==h&&mod(v)===0)
   if(z>=0)return at(1,at(z,evalJ(as[z])))
   let lm=localMark(a),off=ports.length
   for(let [c,word] of lm.terms){
    ports.push([s*c*par(sum(as.map(x=>Math.floor(x/7)))),w+as.map((v,j)=>j===h?word:Xname(v)).join('')])
    back.push([i,h])
   }
   return seq(at(1,prod(...as.map((v,j)=>j===h?lm.step:evalJ(v)))),
    iso(([p,v])=>[off+v[h][0],p.concat(v.slice(0,h),v[h][1],v.slice(h+1))],([o,x])=>{
      let b=o-off,r=w.length+h,len=lm.terms[b][1].length
      return [x.slice(0,w.length),[...x.slice(w.length,r),[b,x.slice(r,r+len)],...x.slice(r+len)]]
    }))
  })
 })
 let wm=markW(k),wi=ports.length
 if(k!==null)ports.push([-1,'S'])
 const split=(s,x)=>{
  if(x[0]===-1)return [1-s,x]
  let [i,[p,v],m]=x
  if(s){
   let h=m;m=[h,v[h][2]];v=set(v,h,v[h].slice(0,2))
  }
  let [t,y]=marks(v.map(charge),s,m)
  if(!t)return [0,[i,[p,v],y]]
  let [h,r]=y
  return [1,[i,[p,set(v,h,[...v[h],r])],h]]
 }
 const evaluate=(s,x)=>{
  if(s&&x[0]===wi||!s&&x[0]===-1){
   let [t,y]=wm(s,s?x[1][0]:[...x[1],x[2]])
   return t?[1,[wi,[y]]]:[0,[-1,y.slice(0,4),y[4]]]
  }
  let [i,h]=s?back[x[0]]:[x[0],x[2]]
  let [t,y]=routes[i][h](s,s?x:x[1])
  return t?[1,y]:[0,[i,y,h]]
 }
 return link(ports,close(rev(seq(split,evaluate)),([i,x,m])=>{
   let l=i===-1?x[0]+x[2]:degree(x)
   ok(Math.abs(l)>m)
   let [j,r,y]=match([i,l,x]);ok(l===r)
   return [j,y,m]
 }))
}
function quartic(){
 let legs=[{s:1,w:'XX',as:[2,-2]},{s:-1,w:'YY',as:[1,-1]},{s:1,w:'XZ',as:[0,0]}]
 let match=descent(legs,[-1,0],0),{ports,step}=evaluation(legs,-3)
 return net('quartic',[[1,'YYYZ'],[-1,'XXXY'],[-1,'XZZZ']],[scale(link(ports,
 close(rev(step),([i,x])=>{let [j,,y]=match([i,degree(x),x]);return [j,y]})),-1)])
}
const inv=w=>[...w].map(inverse).join(''),rep=(n,w)=>range(Math.abs(n)).map(()=>[Math.sign(n),w]),
 ell=['Ux','Vy','Wz'],f=[[-1,'YYYxxxz'],[-1,'ZZZyyyx'],[1,'XXXzzzy']],
 adj=[[9,1,3],[-3,9,-1],[-1,3,9]]
function cubic(i){
 let a=Xname(i),b=Xname(2*i),c=Xname(3*i),sig=par(Math.floor(3*i/7))
 let legs=[{s:1,w:'',as:[i,i,i]},
  {s:sig,w:a+a+inv(c+a),as:[3*i,i,-i]},
  {s:-sig,w:b+b+inv(c+a),as:[0,i,2*i]}]
 let raw=derivative(legs,[0,i,mod(3*i)].sort((a,b)=>a-b),3*i)
 let out=[...rep(3,ell[i-1]),[i===2?1:-1,ell[[2,0,1][i-1]]],...rep(i===3?0:-1,''),[-f[i-1][0],f[i-1][1]]]
 return net('cubic',out,[scale(raw,1,inv(a.repeat(3)))])
}
function fourth(k){
 let H=11+k,I=[0,1,2,k===2?5:3],h=H-sum(I)
 let legs=I.map(b=>{
  let as=I.filter(x=>x!==b).concat(h+b),ds=as.map(x=>x-b)
  return {s:-par(sum(ds.map(x=>Math.floor(x/7)))),w:String(mod(5-(k-3)*b+2*b*b))+inv(ds.map(Xname).join('')),as}
 })
 return derivative(legs,I,H,k)
}

// Quintuple product: V term [n,branch] with distinct E(Q^2)
// to the two Jacobi indices.
function quint(s,x){
 let n,r,b,j,v
 if(s){
  r=x[0]+2*x[1];v=x[1];b=mod(r,3);n=(r-b)/3
  if(b===2){v=2*n+1-v;return [1,[r-2*v,v]]}
  j=v-n
 }
 let [t,y]=pent(s,s?(b?j:-j):x[1])
 if(!t)return [0,[s?[n,b]:x[0],y]]
 ;[n,b]=x[0];v=n+(b?y:-y);return [1,[3*n+b-2*v,v]]
}
const Vprod=seq(iso(x=>[x,null],x=>x[0]),at(1,rev(Eremove)),
 iso(([x,[d,u]])=>[[x,d],u],([[x,d],u])=>[x,[d,u]]),
 at(0,quint),at(0,prod(rev(jac),rev(jac))),
 iso(([[p,[a,b,d]],u])=>[p,a,b,[d,u]],([p,a,b,[d,u]])=>[[p,[a,b,d]],u]),
 at(3,Eremove),iso(([p,a,b])=>[p,a,b],x=>[...x,null]))
function opposite(s,x){
 if(s){
  let [e,[[a,b,d],...u]]=x
  let even=c=>c.filter(i=>i%2===0).map(i=>i/2),odd=(c,h)=>c.filter(i=>i%2).map(i=>(i+h)/2)
  let r=even(a),t=even(b)
  return [0,[[[r,t,e],odd(a,-1),odd(b,1)],[[r,t,d],...u]]]
 }
 let [[[a,b,e],r,t],[[c,h,d],...u]]=x
 for(let [l,m] of [[a,c],[b,h]]){
  let v=[...new Set(l.concat(m))].sort((a,b)=>a-b).find(i=>l.includes(i)!==m.includes(i))
  if(v!==undefined){
   let flip=p=>p.includes(v)?p.filter(i=>i!==v):desc([...p,v])
   return [0,l===a?[[[flip(a),b,e],r,t],[[flip(c),h,d],...u]]:[[[a,flip(b),e],r,t],[[c,flip(h),d],...u]]]
  }
 }
 let merge=(p,r,h)=>desc(p.map(i=>2*i).concat(r.map(i=>2*i+h)))
 return [1,[e,[[merge(a,r,1),merge(b,t,-1),d],...u]]]
}
// At 2a>3 reflect product charges by exchanging complementary sets.
function Vlink(a){
 let flip=([[p,q,d],...u])=>[[q.map(i=>i-1),p.map(i=>i+1),d],...u]
 let f=seq(at(0,Vprod),opposite,a>1?at(1,iso(flip,flip)):id)
 return link([[1,'abc'[a-1]+Xname(a)],[-1,'E'+Xname(2*a)]],([s,x])=>f(s,x))
}
const ep=[1,-1,-1,1],res=[0,1,2,5]
function euler(i){
 let ports=res.map((r,h)=>[ep[h],'abEc'[h]+mod(i-r)])
 let split=(s,x)=>{
  if(s){
   let [h,[v,p]]=x
   if(h===2){let [t,y]=pent(0,v);return t?[0,[7*y-1,p]]:[1,[2,[y,p]]]}
   let [n,b]=v,a=h===3?3:h+1
   return [0,[b?-7*n-a-1:7*n+a-1,p]]
  }
  let [m,p]=x,r=mod(m+1)
  if(!r)return [1,[2,[pent(1,(m+1)/7)[1],p]]]
  let a=Math.min(r,7-r),b=+(r>3)
  return [1,[a===3?3:a-1,[[((b?-1:1)*(m+1)-a)/7,b],p]]]
 }
 let raw=link(ports,close(rev(seq(at(0,pent),split)),x=>{let y=toggle(x);ok(y);return y}))
 let links=[raw]
 for(let h of [0,1,3]){
  let a=h===3?3:h+1
  links.push(scale(Vlink(a),-ep[h],String(mod(i-res[h]))+inv(Xname(a))))
 }
 return net('Euler'+i,res.map((r,h)=>[ep[h],['Yx','Zy','','Xz'][h]+mod(i-r)]),links.map(l=>scale(l,1,'e')))
}
const mon={A:'XXXY',B:'XZZZ',C:'YYYZ',O:''},ms=['ZZ','YZ','YY','XZ','XY','XXYYZZ','XX'],
 z=i=>String(i)+inv(ms[i]),mult=['XY','XZ','yz','YZ','xz','xy'],
 Rwords=['CBAA','CBBA','OOOA','CBCA','COOO','OBOO']
function rows(){
 return range(6).map(h=>net('row'+h,res.map((r,j)=>[ep[j],mon[Rwords[h][j]]+z(mod(h+1-r))]),[scale(euler(h+1),1,mult[h])]))
}

// Match R_0 - R_r, r=1,2,3. The extra S_3 for r=3 cancels by conjugation.
function engine(observe){
 const raw=[0,1,2].map(k=>{
  let L=cached(fourth(k))
  return link(L.ports.map(([s,w])=>[s,w==='S'?'pqr'[k]:w]),L.mate)
 })
 const cs=[1,2,3].map(cubic).map(cached),Q=cached(quartic()),R=rows().map(cached)
 return [1,2,3].map(r=>difference(r,raw,cs,Q,R,observe))
}
function difference(k,raw,cs,Q,R,observe){
 let xyz='XYZ',second=k===2
 let coeff=[[3,-1,0],[2,1,-1],[2,0,1]][k-1]
 let links=coeff.flatMap((n,i)=>copies(-n,raw[i],xyz))
 for(let i of [second?1:0,2])links.push(scale(cs[i],-1,xyz+'5'))
 let parts=second?
  [[-1,5,'BB'],[1,5,'AA'],[3,3,'B'],[-1,4,'A'],[-2,1,'C']]:
  [[-1,5,'CC'],[1,5,'AA'],[2,3,'B'],[-3,4,'A'],[1,1,'C']]
 let boundary=[[1,'p'],[1,'p'],[1,'5'],[1,'pqr'[k-1]]]
 if(k!==3)boundary.push([-1,'pqr'[k]])
 let L=boundary.map(([s,w])=>[s,xyz+w]),T=parts.flatMap(([n,j,w])=>rep(n,[...w].map(c=>mon[c]).join('')+z(j)))
 let source=net('source'+k,L.concat(T),links)
 let [u,v,w,h]=second?[-1,0,-1,0]:[0,-1,-1,1],factors=[[u,''],[v,''],[-u,'C'],[w,''],[w,'B'],[h,'A']]
 // Each port has up to two four-slot monomials and one z spectator.
 let pool=new Map(),forward=new Map(),next=new Map(),route=[]
 function addPort(address,sign,j,word,order){
  let n=word.length,idx=route.length
  forward.set(key(address),idx)
  let step=seq(iso(x=>[...range(n).map(i=>x.slice(4*i,4*i+4)),x.slice(4*n)],x=>x.flat()),
   prod(...[...word].map(c=>c==='C'?((s,x)=>{
     let [i,y]=Q.mate(s?[x[0]==='A'?1:2,x[1]]:[0,x])
     return i?[1,[i===1?'A':'B',y]]:[0,y]
   }):iso(x=>[c,x],x=>x[1]))))
  route.push({step,address})
  function choices(i,a){
   if(i<n){for(let c of word[i]==='C'?'BA':word[i])choices(i+1,a+c);return}
   let bucket=j+a.split('').sort().join('')
   if(!pool.has(bucket))pool.set(bucket,[[],[]])
   let [tag,...base]=order
   pool.get(bucket)[+(sign<0)].push({idx,a,order:[...base,...[...a].map(c=>+(c==='A')),tag]})
  }
  choices(0,'')
 }
 let count=L.length
 parts.forEach(([n,j,w],i)=>range(Math.abs(n)).forEach(tag=>addPort([-1,0,count++],Math.sign(n),j,w,[tag,1,i])))
 factors.forEach(([n,c],i)=>res.forEach((r,q)=>{
  let j=mod(i+1-r)
  range(Math.abs(n)).forEach(t=>addPort([i,t,q],-Math.sign(n)*ep[q],j,c+Rwords[i][q].replace('O',''),[t,0,i,j]))
 }))
 function cmp(x,y){for(let i in x.order){let d=x.order[i]-y.order[i];if(d)return d}return 0}
 for(let [a,b] of pool.values()){
  ok(a.length===b.length);a.sort(cmp);b.sort(cmp)
  a.forEach((x,i)=>{let y=b[i];next.set(x.idx+x.a,y);next.set(y.idx+y.a,x)})
 }
 ok(next.size===2*(second?17:16),"template "+k+" "+next.size)
 if(observe)observe(k,route,pool,next,L.length)
 function wire(addr,x){
  let i=forward.get(key(addr)),[s,y]=route[i].step(0,x)
  while(s){
   hit('wire'+k)
   let a=y.slice(0,-1),label=a.map(r=>r[0]).join(''),to=next.get(i+label)
   let slots={A:[],B:[]}
   for(let [c,r] of a)slots[c].push(r)
   i=to.idx
   ;[s,y]=route[i].step(1,[...[...to.a].map(c=>[c,slots[c].shift()]),y.at(-1)])
  }
  return [route[i].address,y]
 }
 let done=link(L,([p,x])=>{
  let i=-1,t=0
  for(;;){
   if(i===-1){[p,x]=source.mate([p,x]);if(p<L.length)return [p,x]}
   else{let a=factors[i][1]?4:0,[q,y]=R[i].mate([p,x.slice(a)]);p=q;x=x.slice(0,a).concat(y)}
   ;[[i,t,p],x]=wire([i,t,p],x)
  }
 })
 return net('strip'+k,boundary,[scale(done,1,'xyz')])
}
function* partitions(n,m=n){
 if(!n){yield [];return}
 for(let i=Math.min(m,n);i>=1;i--)for(let p of partitions(n-i,i))yield [i,...p]
}
// Ports 0,1,2 represent S_0, -S_6 (conjugated), D.
// Ports 3,4 represent S_(r-1), -S_r. Port 4 for r=3 uses conjugation.
function walk(maps,r,p){
 let h=rank(p),source=mod(h)
 ok(source===0||source===r)
 let port=source===0?(h===0?2:h>0?1:0):(h>0?3:4)
 let data=port===2?p:port===1?[-h/7,conj(p)]:[(h-source)/7,p]
 let path=[]
 for(;;){
  path.push([port,data])
  let [i,[x]]=port===4&&r===3?[4,[[-1-data[0],conj(data[1])]]]:maps[r-1].mate([port,[data]])
  path.push([i,x])
  hit('boundary'+r)
  let j=i===2?0:i===1?-7*x[0]:7*x[0]+(i>=3?r:0)
  let q=i===2?x:i===1?conj(x[1]):x[1],b=rank(q)
  if(i!==2){
   let a=j-Number(i===1||i===3)
   ok((b<=a)===(a<0),'invalid cutoff')
  }
  if(b===j){ok(mod(j)===r-source&&sum(p)===sum(q),'rank or size');return [q,path]}
  if(j===0){
   port=i===2?(b>0?0:1):2
   data=port===2?q:[0,port===1?conj(q):q]
  }else{
   port=i===0?1:i===1?0:i===3?4:3
   data=port===1?[-j/7,conj(q)]:[(j-(port>=3?r:0))/7,q]
  }
 }
}
function orbit(p,maps=engine()){
 ok(p.length&&p.every((x,i)=>Number.isSafeInteger(x)&&x>0&&(!i||x<=p[i-1]))&&mod(sum(p))===5,'partition')
 let s=mod(rank(p)),r=Math.min(s,7-s)
 let base=s>3?conj(p):p
 if(r)base=walk(maps,r,base)[0]
 const [a,b,c]=[1,2,3].map(t=>walk(maps,t,base)[0])
 const row=[base,a,b,c,conj(c),conj(b),conj(a)]
 ok(eq(row[s],p),'orbit membership')
 return row
}
function construct(N){
 for(let k of Object.keys(stats))delete stats[k]
 ok(Number.isSafeInteger(N)&&N>=5&&N%7===5,'expected N=7n+5')
 const P=[...partitions(N)],maps=engine(),seen=new Set(P.map(key)),cycles=[],paths=[]
 for(let p of P)if(!mod(rank(p))){
  const triples=[1,2,3].map(r=>{
   let [q,path]=walk(maps,r,p),[back,revpath]=walk(maps,r,q)
   ok(eq(back,p)&&eq(path,revpath.reverse()),'reverse boundary trace')
   return [q,path]
  })
  let [a,b,c]=triples.map(v=>v[0]),row=[p,a,b,c,conj(c),conj(b),conj(a)]
  row.forEach((q,i)=>ok(mod(rank(q))===i&&seen.delete(key(q)),'coverage'))
  cycles.push(row);paths.push(triples.map(v=>v[1]))
 }
 ok(!seen.size)
 return {N,partitions:P.length,cycles,paths,stats:{...stats}}
}
if(require.main===module){
 let arg=process.argv[2]
 if(arg==='orbit'){
  let p=process.argv.slice(3).filter(x=>!x.startsWith('--')).map(Number),row=orbit(p)
  console.log(JSON.stringify({cycle:row,successor:row[mod(rank(p)+1)]}))
 }else{
  let r=construct(Number(arg||5))
  require('node:fs').writeFileSync('cycles-'+r.N+'.json',JSON.stringify(r)+'\n')
  console.log(r.N,r.partitions,r.cycles.length,r.stats)
 }
}
module.exports={construct,orbit,engine,walk,markedZero}
