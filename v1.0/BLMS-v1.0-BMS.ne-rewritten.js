// BLMS v1.0 · BMS 对齐版。保留纯矩阵版的标准项与序型。
// 默认按列加括号、格间加逗号。等价表示「简化视图」仅给多位数加括号。
// Limit[4][2] = (0)(1,1,1)(2,2,2)，简写为 0 111 222。
// 空矩阵写 ∅。单列零在原视图写 (0)，在简化视图写 0。
// 只调整顶项和高种子的下标。一般项使用 BLMS 的复制与合成规则。
// BLMS v1.0 · 父项与阶差。每格 [x,d] 从父列 x 指到 x+d，按父列递增存放。
(()=>{
'use strict'
const top='Limit',last=A=>A[A.length-1],range=(a,b)=>Array.from({length:b-a},(_,i)=>i+a)
function trimColumn(c){
  let d=c.length
  while(d>1&&c[d-1]===0)d--
  return d===c.length?c:c.slice(0,d)
}
function format(A,compact){
  if(A===top)return top
  if(!A.length)return '∅'
  if(!compact)return A.map(c=>'('+trimColumn(c).join(',')+')').join('')
  return A.map(c=>trimColumn(c).map(x=>x<10?String(x):'('+x+')').join('')).join(' ')
}
const lim=A=>A===top||!!A.length&&last(A)[0]>0
function ok(b,m='非标准矩阵'){if(!b)throw Error(m)}
function nat(n){n=Number(n);ok(Number.isSafeInteger(n)&&n>=0,'请输入自然数');return n}
function cmp(A,B){
  if(A===B)return 0
  if(A===top||B===top)return A===top?1:-1
  if(typeof A==='number')return Math.sign(A-B)
  for(let i=0;i<Math.min(A.length,B.length);i++){const d=cmp(A[i],B[i]);if(d)return d}
  return Math.sign(A.length-B.length)
}
function budget(){let free=28000000;return n=>ok((free-=n)>=0,'超过计算预算，未输出截断值')}
const end=([x,d])=>x+d, arc=(x,y)=>[x,y-x]
function col(c,o=null){
  const r=end(last(c)),p=last(c)[0],a=c[0][0]
  return {c,o,r,p,a,q:c.length>1?end(c[c.length-2]):a}
}
const seed=n=>range(1,n+1).map(r=>col(range(0,r).map(x=>[x,1])))
function column(v,H){
  const t=[H[v.q]]
  for(let i=v.c.length-3;i>=0;i--)t.push(H[end(v.c[i])]+1)
  if(v.c.length>1)t.push(H[v.a]+1)
  return t
}
function visible(A){
  const H=[0]
  return A.map(v=>{const t=column(v,H);H.push(t[0]+1);return t})
}
function joint(P,V){
  return P&&V.c.length>1&&P.c.length===V.c.length&&
    P.c.every((u,i)=>end(u)===V.c[i][0]&&(!i||!cmp(u,V.c[i-1])))
}
function bridge(A,v){
  let x=end(v.c[0])
  if(v.c.length<2||v.p>=x)return null
  while(A[x-1].q>v.p)x=A[x-1].q
  return x
}
function root(A){
  const v=last(A),s=new Set(v.c.map(z=>z[0]))
  let t=v.p
  const take=x=>{if(x!==null&&v.a<=x&&x<t&&!s.has(x))t=x}
  for(let j=A.length;j>=t;j--){
    const u=A[j-1];take(bridge(A,u))
    for(const z of u.c){take(z[0]);take(end(z))}
  }
  return t
}
// 只在有空隙要传时回查复制父项。旧路径分成平移段和原位段，中间沿控制列接通。
function chain(v,i,tick){
  const todo=[]
  for(;;){
    let path=[]
    while(v.o){
      tick(1)
      const o=v.o,u=o.prev
      if(o.ctrl)todo.push({o,y:u.c[i+1][0]})
      else if(o.addr)todo.push(o)
      else{
        const b=end(v.c[i])
        if(b>=u.r){path=[b];break}
        i=0
        while(end(u.c[i+1])<=b)i++
        const d=b-end(u.c[i])
        if(d)todo.push({d})
      }
      v=u
    }
    for(;;){
      if(!path.length||!todo.length)return path
      tick(path.length)
      const g=todo.pop()
      if(g.head){path=g.head.concat(path,g.tail);continue}
      if(g.addr){path=path.map(x=>g.addr[x]);continue}
      if(g.d){path=path.map(x=>x+g.d);continue}
      const {t,ctrl}=g.o
      let j=0
      while(j<path.length&&path[j]>=t)path[j++]+=ctrl.r-t
      if(j===path.length||path[j]<ctrl.a)continue
      if(g.y>=ctrl.a)return []
      v=ctrl;i=v.c.findIndex(z=>z[0]===path[j])
      if(i<=0||i+1>=v.c.length)return []
      todo.push({head:path.slice(0,j),tail:path.slice(j)})
      break
    }
  }
}
function inside(A,P){
  let z=A.length
  for(let i=P.length-1;i>=0;i--){while(z>P[i])z=A[z-1].q;if(z!==P[i])return false}
  return true
}
// 先补格，再沿第一父链补列。临时表 rec 每次展开后丢弃。
function grow(A,u,e,rec,cap,tick){
  const c=[]
  for(let i=0;i<u.c.length;i++){
    const z=u.c[i],x=z[0],b=end(z)
    c.push(z)
    if(!i||i+1===u.c.length||!rec.has(b))continue
    const P=chain(u,i,tick),Z=rec.get(last(P))
    if(!Z)continue
    const h=Z.length
    tick(h*(P.length+1))
    if(P.slice(0,-1).some((p,j)=>cmp(rec.get(p)||[],range(P[j+1]+1,P[j+1]+h+1))))continue
    if(x<Z[0]&&last(Z)<Math.min(u.c[i+1][0],end(u.c[0]))&&u.p<b+1&&b+h<end(u.c[i+1])
      &&inside(A,Z.concat(range(b+1,b+h+1))))
      for(let l=0;l<h;l++)c.push(arc(Z[l],b+1+l))
  }
  const Z=[]
  if(e!==null)for(let x=A[e-1].q;x>u.p;x=A[x-1].q)Z.push(x)
  if(Z.length)rec.set(u.r,Z.reverse())
  for(let j=0;j<=Z.length&&A.length<cap;j++){
    tick(c.length+j)
    if(j)c.push(arc(Z[j-1],u.r+j))
    A.push(c.length===u.c.length?u:col(c.slice(),{prev:u}))
  }
}
function expand(A,n,tick,cap=Infinity){
  if(A===top){tick(n*(n+1));return seed(n)}
  const N=A.length,C=last(A),Y=A.slice(0,-1)
  if(!n||!N||!C.p)return Y
  const P=A[N-2]
  if(joint(P,C)){
    const u=col(P.c.map(([x,d],i)=>[x,d+C.c[i][1]])),c=u.c.slice()
    for(let j=0;j<n&&Y.length<cap;j++){
      tick(c.length+2)
      if(j)c.push([N+j-2,2])
      Y.push(j?col(c.slice(),{prev:u}):u)
    }
    return Y
  }
  const t=root(A),w=N-t,rec=new Map(),addr=range(0,N)
  let block=A.slice(t-1),gaps=block.map(v=>bridge(A,v))
  for(let r=0;r<n;r++){
    tick(2*block.length)
    const K=last(block),b=t+r*w,delta=new Map(K.c)
    const shift=x=>x>=b?w:x<K.a?0:delta.get(x)
    const f=x=>x+shift(x)
    const copy=[]
    for(let j=0;j<block.length;j++){
      const v=block[j];tick(v.c.length*5)
      const c=v.c.map(([x,d])=>[f(x),d+shift(x+d)-shift(x)])
      const q=col(c,{prev:v,ctrl:K,t:b})
      if(gaps[j]!==null)gaps[j]=f(gaps[j])
      copy.push(q)
      if(j+1===block.length)break
      addr[q.r]=Y.length+1
      const u=col(c.map(z=>arc(addr[z[0]],addr[end(z)])),{prev:q,addr})
      grow(Y,u,gaps[j]===null?null:addr[gaps[j]],rec,cap,tick)
      if(Y.length>=cap)return Y
    }
    block=copy
  }
  return Y
}
function recover(T,tick){
  const m=T.length,H=[0];tick(m*(m+1))
  let A=seed(m)
  for(let j=0;j<m;j++){
    for(;;){
      tick(j+1);ok(A.length>j)
      const c=column(A[j],H),d=cmp(c,T[j])
      if(!d){H.push(c[0]+1);break}
      ok(d>0&&A[j].p>0)
      A=expand(A.slice(0,j+1),m-j,tick,m)
    }
  }
  return A
}
// 列内去掉阶梯 (d-2,d-2,d-3,...,1,0)。单格不变。
// 最长的 0 11 111 ... 1^h 前缀只写成 0 1^h。
const offset=(d,i)=>d<=2?0:d-1-Math.max(1,i)
function align(V){
  const B=[]
  let prefix=true
  for(let i=0;i<V.length;i++){
    const c=V[i],d=c.length
    const u=d<=2?c:c.map((x,j)=>x-offset(d,j))
    if(i&&prefix&&d===i+1&&u.every(x=>x===1)){
      B[1]=u
    }else{
      if(i)prefix=false
      B.push(u)
    }
  }
  return B
}
// 第二列的高度决定展开的种子前缀。恢复后照 v1.0 判定标准性。
// 接受 BMS 常用的列尾补零，输出总是省略补零。
function readAligned(T,tick){
  const B=T.map(c=>{
    ok(Array.isArray(c)&&c.length&&c.every((x,i)=>Number.isSafeInteger(x)&&x>=0&&(!i||c[i-1]>=x)),
      '每列应由不递增的自然数组成')
    return trimColumn(c)
  })
  if(!B.length)return []
  ok(B[0][0]===0,'第一列应为零列')
  const h=B.length>1&&B[1][0]===1?B[1].length:1
  const m=B.length+Math.max(0,h-2)
  ok(m*(m+1)<=28000000,'超过计算预算，未输出截断值')
  // 未压缩的种子前缀会使同一项有多种写法。
  if(h>=2&&B.length>2)ok(!(B[2].length===h+1&&B[2].every(x=>x===1)),
    '请合并开头连续增高的全 1 列')
  if(h>=2&&B.length===2){tick(h*(h+1));return seed(h)}
  const V=[[0]]
  for(let i=2;i<=h;i++)V.push([i-1,...range(1,i).reverse()])
  for(let i=h>=2?2:1;i<B.length;i++){
    const c=B[i]
    V.push(c.length<=2?c:c.map((x,j)=>x+offset(c.length,j)))
  }
  return recover(V,tick)
}
// 压缩前缀按高度比较，与原序一致。其余列在首个分歧处恢复阶梯。
function compare(A,B){
  if(A===B||A===top||B===top)return cmp(A,B)
  for(let i=0;i<Math.min(A.length,B.length);i++){
    const u=trimColumn(A[i]),v=trimColumn(B[i])
    if(i<2||u.length===v.length){
      const d=cmp(u,v)
      if(d)return d
      continue
    }
    for(let j=0;j<Math.min(u.length,v.length);j++){
      const d=u[j]+offset(u.length,j)-v[j]-offset(v.length,j)
      if(d)return Math.sign(d)
    }
    return Math.sign(u.length-v.length)
  }
  return Math.sign(A.length-B.length)
}
const cache=new WeakMap()
function data(X,tick){return X===top?top:cache.get(X)||readAligned(X,tick)}
function output(A){const T=align(visible(A));cache.set(T,A);return T}
// 旧 T_1 仍由 (0)(1)[0] 到达。高度 h>=3 的种子 T_h 保留原来的
// 全部孩子（下标加一），并在开头插入旧的后代 T_1。故标准项集合相同。
// recover 内部仍使用原展开，以原始列数对齐各列。
function alignedStep(A,n,tick){
  if(A===top&&n===1)return expand(seed(2),1,tick)
  if(A!==top&&A.length>=3&&last(A).c.length===A.length&&
     A.every((v,i)=>v.c.length===i+1)){
    if(n===0)return A.slice(0,1)
    return expand(A,n-1,tick)
  }
  return expand(A,n,tick)
}
function FS(X,n){const t=budget();return output(alignedStep(data(X,t),nat(n),t))}
function parse(input,compact){
  const s=String(input).toUpperCase().trim().replace(/（/g,'(').replace(/）/g,')').replace(/，/g,',')
  const head=s.split('[',1)[0],p=head.trim().replace(/\s+/g,''),bs=s.slice(head.length).replace(/\s+/g,'')
  ok(/^(?:\[\d+(?:\^\d+)?\])*$/.test(bs),'下标应为 [n] 或 [n^r]')
  const t=budget()
  let A
  if(p==='LIMIT')A=top
  else if(!p||p==='∅'||(p==='0'&&!compact))A=[]
  else if(p==='0')A=seed(1)
  else if(p==='S')A=expand(seed(3),1,t)
  else if(/^0+(?:\s+(?:\d|\(\d+\))+)+$/.test(head.trim())){
    const columns=head.trim().split(/\s+/).map(w=>
      Array.from(w.matchAll(/\((\d+)\)|(\d)/g),m=>nat(m[1]??m[2])))
    A=readAligned(columns,t)
  }
  else{
    ok(/^(?:\(\d+(?:,\d+)*\))+$/.test(p),'例如 0 111、(0)(1,1,1) 或 Limit[3]')
    A=readAligned(p.slice(1,-1).split(')(').map(r=>r.split(',').map(nat)),t)
  }
  for(const k of bs.matchAll(/\[(\d+)(?:\^(\d+))?\]/g)){
    const n=nat(k[1]);let loops=nat(k[2]||1)
    t(loops)
    while(loops--){ok(A.length,'已到零');A=alignedStep(A,n,t)}
  }
  return A===top?top:output(A)
}
const view=compact=>({plain:A=>format(A,compact),from_display:s=>parse(s,compact)})
register_notation({id:'blms-v1-0-bms',name:'Basic Laver Matrix System v1.0 · BMS 对齐版',simple_name:'BLMS v1.0 BMS 对齐版',
  init:()=>[top,[]],display:view(false),display_equiv:{'简化视图':view(true)},is_limit:lim,compare,FS})
})()
