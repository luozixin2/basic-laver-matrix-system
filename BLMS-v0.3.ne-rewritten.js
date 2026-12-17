/* Basic Laver Matrix System (BLMS) v0.3 试验版  ·  2026-12-16
 * 末尾注释给出 v0.2 在 I040 下的无穷降链、复核代码，以及本版修复的证明。
 * 本版排除了这族反例。I040 良序及四列目标的序型仍待证明。
 * 在 NE-rewritten 的自定义记号面板上传本文件。无外部依赖。
 * 输入 Limit[3][2] 或 (0)(1,1)(2,1)(3,3,1)，再取 [n][0] 得 D_n (n>=2)。
 * Limit[n] 为 n 列对角种子，Limit[0] 为空。S = Limit[3]，L = S[2]。
 * I030、I040 等为 D_n 的输入缩写。它们不对序型或同构作任何断言。
 * 仅接收从对角种子经有限步展开可达的矩阵。标准性与全局良序是两回事。
 *
 * 列号始于 1，根为 0。列首位 h 表示选深度 h 的父节点，本列深度 h+1。
 * 其余位 t 依次选更远的、深度 t-1 的祖先。按矩阵与列两级字典序比较。
 * 选点自远至近为 a,v0,...,v(d-2)，再取 v(d-1)=本列 i。
 * 从 a 朝 i 走 d 步，经过 u0=a,...,ud。第 j 条边与 vj 配对。
 * 末列控制，删去末列 N，复制从 p=u(d-1) 到 N-1 的块。
 * u0,...,u(d-2) 接到前一份 v0,...,v(d-2) 的正式像，第一份用原点。
 * 更早的祖先不动。块内逐列复制。每条旧边伸长为搬运后两端的深度差，
 * 直达本列的末边长 1。非末边从配对点的正式像起按需取同一份里仍在
 * 父链上的连续成员，份外只能取一个点。若有缺额，仅当来源边终点就是
 * 配对点本身，并且已取的连续段紧贴书写位置，才可能补列。还要求
 * 此终点为控制列的起点，且控制列第一次配对只沿原父链走一步。
 * 其余缺额截去。接着生成末边长度那么多列。每写一列，下一列就把它
 * 加作最近祖先。trace 中 spill 为实际补列数，discard 为舍去的缺额。
 * 补完后的第一个常规成员是正式像。临时映射只活在本次展开内部。
 * [0] 删尾，[1] 写首个新列即停，[n+1] 写 n 个完整块 (n>=1)。
 * 数学规则不设机器上限。程序超出资源预算会显式报错，不返回截断结果。
 * 参考 https://github.com/hzyhhzy/laver-table-results/tree/main/iblp/030/paper
 * 可在 Node 中直接运行本文件自检，也可用 debug.trace(debug.parse("S"),3)。
 */
(function(){
'use strict';
const TOP='Limit';
const diagonal=n=>{
    n=nat(n);limit(n<=100000);
    return Array.from({length:n},(_,i)=>i?[i,i]:[0]);
};
const end=a=>a[a.length-1];
function ok(b,msg='父链不相容'){if(!b)throw Error(msg)}
function limit(b){if(!b)throw RangeError('超过计算预算，没有返回部分结果')}
function nat(n){n=Number(n);ok(Number.isSafeInteger(n)&&n>=0,'需要自然数');return n}
function budget(){let count=0;return (n=1)=>limit((count+=n)<=20000000)}
function lex(a,b,ord){
    for(let j=0;j<Math.min(a.length,b.length);j++){
        const d=ord(a[j],b[j]);if(d)return d;
    }
    return Math.sign(a.length-b.length);
}
const vec=(a,b)=>lex(a,b,(x,y)=>Math.sign(x-y));
const cmp=(a,b)=>a===TOP?(b===TOP?0:1):b===TOP?-1:lex(a,b,vec);
const isLimit=x=>x===TOP||!!(x.length&&end(x)[0]);
const show=X=>X===TOP?TOP:X.length?X.map(c=>'('+c.join(',')+')').join(''):'∅';
const display=show;
// K[i] is a far-to-near list of genuine ancestors, including the parent.
// The live path gives the last available node at every tree depth.
function tree(X,charge=budget()){
    const K=[[]],H=[0],path=[0];
    for(const row of X){
        charge(row.length+1);
        const h=row[0];
        ok(row.length&&h>=0&&h<path.length,'首格跳过了必要的父项');
        const k=[];
        for(let j=row.length-1;j>=1;j--){
            const t=row[j]-1;
            ok(t>=0&&t<h&&(!k.length||t>H[end(k)]),'祖先高度应严格分开');
            k.push(path[t]);
        }
        k.push(path[h]);K.push(k);H.push(h+1);
        path.length=h+1;path.push(H.length-1);
    }
    return {K,H};
}
function pairs(T,i,charge=budget()){
    const k=T.K[i],a=k[0],d=k.length;
    let j=i;const u=[];
    while(j>a){
        charge();if(T.H[j]<=T.H[a]+d)u.push(j);
        j=end(T.K[j]);
    }
    ok(j===a&&u.length===d);
    u.push(a);u.reverse();
    return {a,p:u[d-1],u,v:k.slice(1).concat(i)};
}
function expand(X,n,log=null,charge=budget(),upto=Infinity){
    n=nat(n);
    if(X===TOP)return diagonal(n);
    if(!n||!isLimit(X))return X.slice(0,-1);
    const T=tree(X,charge),N=X.length,C=pairs(T,N,charge),p=C.p;
    const Y=X.slice(0,-1),H=T.H.slice(0,N);
    ok(p>0&&p<N);
    let prev=null,total=0;
    const live=[0];
    for(let i=1;i<N;i++){live.length=H[i];live.push(i)}
    function append(w){
        limit(Y.length<100000&&(total+=w.length)<=2500000);
        charge(w.length+1);
        ok(w.every((i,j)=>live[H[i]]===i&&(!j||H[w[j-1]]<H[i])),'祖先未存活');
        const row=[H[end(w)]];
        live.length=row[0]+1;live.push(Y.length+1);
        for(let j=w.length-2;j>=0;j--)row.push(H[w[j]]+1);
        H.push(row[0]+1);Y.push(row);
    }
    for(let b=1;b<Math.max(n,2);b++){
        const cur=new Map(),support=new Map();
        for(let j=0;j<C.v.length-1;j++){
            const v=C.v[j];
            cur.set(C.u[j],prev?prev.get(v):v);
        }
        function image(j){
            const e=j<C.a?j:cur.get(j);
            ok(e!==undefined,'需要的祖先没有搬入');return e;
        }
        for(let i=p;i<N;i++){
            const {a,u,v}=pairs(T,i,charge),base=Y.length+1;
            const w=[image(a)],widths=log?[]:null;let spill=0,discard=0;
            for(let j=0;j<v.length;j++){
                const e=u[j+1],z=v[j];
                const len=e===i?1:H[image(e)]-H[image(u[j])];
                ok(len>=1,'复制后的父边应为正长');
                if(widths)widths.push(len);
                if(z!==i){
                    const f=image(z);
                    const bound=Math.min(len,support.get(z)??1);
                    let cap=1;
                    while(cap<bound&&live[H[f]+cap]===f+cap)cap++;
                    // 在原树上，两条配对边必须首尾相接，各走一步。
                    if(e===z && f+cap===base && z===C.a && C.u[1]===C.v[0])spill+=len-cap;
                    else discard+=len-cap;
                    for(let t=0;t<cap;t++)w.push(f+t);
                }else{
                    if(log)log.push({copy:b,source:i,first:base,widths,spill,discard,head:base+spill,regular:len});
                    cur.set(i,base+spill);support.set(i,len);
                    for(let t=0;t<len+spill;t++){
                        append(w);
                        if(n===1||Y.length>=upto)return Y;
                        w.push(Y.length);
                    }
                }
            }
        }
        prev=cur;
    }
    return Y;
}
function FS(X,n){
    const Y=expand(X,n);
    ok(!X.length||cmp(Y,X)<0,'展开未严格下降');return Y;
}
function trace(X,n){
    if(X===TOP||!isLimit(X))return {result:FS(X,n),log:[]};
    const log=[],result=expand(X,n,log);
    return {control:pairs(tree(X),X.length),log,result};
}

// 同一节点的各个基本项按前缀嵌套。比目标长的部分总能用 [0] 删去。
// 每次只保留长至目标长度的共同展开串。若第一处不同在 r，就必须先
// 删至 r+1 列才能修改那里。因长度固定时字母表有限，严格下降保证终止。
function standard(T,charge=budget()){
    const m=T.length;limit(m<=100000);
    tree(T,charge);
    let X=diagonal(m),r=0;
    while(r<m){
        while(r<m&&vec(X[r],T[r])===0){charge(X[r].length+1);r++}
        if(r===m)break;
        ok(vec(X[r],T[r])>0,'该矩阵不能从对角种子展开得到');
        X=expand(X.slice(0,r+1),m+2,null,charge,m);
        ok(X.length===m,'无法从后继列生成该矩阵');
    }
    return T;
}
function parse(input){
    const s=String(input).replace(/\s/g,'').replace(/（/g,'(').replace(/）/g,')').replace(/，/g,',');
    const first=s.indexOf('[');
    const head=(first<0?s:s.slice(0,first)).toUpperCase();
    const ops=first<0?'':s.slice(first);
    ok(/^(?:\[\d+(?:\^\d+)?\])*$/.test(ops),'展开下标应写作 [2][3] 或 [1^3]');
    const charge=budget();
    let X;
    if(head==='LIMIT')X=TOP;
    else if(head==='S')X=diagonal(3);
    else if(head==='L'||head==='I0')X=expand(diagonal(3),2);
    else if(/^I0[1-9]\d*0$/.test(head)||/^D[1-9]\d*$/.test(head)){
        const n=nat(head[0]==='D'?head.slice(1):head.slice(2,-1));
        ok(n>=2,'层号从 2 开始');
        X=expand(expand(diagonal(3),2),n,null,charge).slice(0,-1);
    }else if(head==='∅'||head==='0'||head==='')X=[];
    else{
        ok(/^(?:\(\d+(?:,\d+)*\))+$/.test(head),'例如 Limit[3][2]、I030 或 (0)(1,1)');
        X=standard(head.slice(1,-1).split(')(').map(z=>z.split(',').map(nat)),charge);
    }
    for(const m of ops.matchAll(/\[(\d+)(?:\^(\d+))?\]/g)){
        let k=nat(m[2]||1);limit(k<=100000);
        while(k--){ok(X.length,'已到零');charge();X=expand(X,nat(m[1]),null,charge)}
    }
    return X;
}
function selfTest(){
    const tests=[
        ['Limit[0]','∅'],['Limit[1]','(0)'],['Limit[2]','(0)(1,1)'],
        ['Limit[3][2]','(0)(1,1)(2,1)(3,3,1)'],
        ['S[3]','(0)(1,1)(2,1)(3,3,1)(4,1)(5,5,1)(6,6,5,1)(7,7,6,5,1)'],
        ['Limit[4][1^5]','(0)(1,1)(2,2)(2,1)'],
        ['I020','(0)(1,1)(2,1)(3,3)'],
        ['I030','(0)(1,1)(2,1)(3,3)(4,3)(5,5)'],
        ['I040','(0)(1,1)(2,1)(3,3)(4,3)(5,5)(6,5)(7,7)'],
        ['I030[1][2]','(0)(1,1)(2,1)(3,3)(4,3)(5,1)(6,6,1)(7,7,6,1)(8,8,7,6,1)(6,6)(7,6)']
    ];
    for(const [t,s] of tests)ok(show(parse(t))===s&&show(parse(s))===s,t);
    for(let h=2;h<=32;h++){
        const X=FS(parse('L'),h);
        const B=Array.from({length:2*h},(_,i)=>i?[i,i%2?i:i-1]:[0]);
        ok(!cmp(FS(X,0),B)&&!cmp(B,parse(show(B))),'D'+h);
    }
    for(const bad of ['(0)(1,1,1)','(0)(0)(1)','(0)(2)','L[-1]']){
        let rejected=false;try{parse(bad)}catch(e){rejected=true}
        ok(rejected,bad);
    }
    const U=parse('I040[2][2][1][2][0^8][2][0^2][1][2][0^17][1][1][2][0^20][1]');
    const test=trace(U,2),row=end(test.log),V=test.result,W=FS(U,3);
    ok(U.length===34&&row.source===33&&row.widths.join(',')==='1,4,1,1'&&
        !row.spill&&row.discard===3&&V.length===44,'旧降链入口');
    ok(!cmp(V,W.slice(0,44))&&!vec(W[44],[44,41,40,20,19,1]),'第 45 列');
    let refused=false;
    try{parse(show(V)+'(44,44,41,40,29)')}catch(e){refused=e.message.includes('不能从对角种子')}
    ok(refused,'旧降链首项必须不可达');
    ok(trace(parse('S'),2).log[0].spill===1,'S 的原地延长');
    const A=parse('I040[2][2][1][2][0^8][2][0^2][1][2][0^17][1][1][2][0^19][1][4][1][2][0^13][2][0^80]');
    const probe=trace(A,2),r=probe.log[0];
    ok(A.length===131&&probe.control.p===46&&r.spill===0&&r.discard===4,'v0.2 反例的切点');
    ok(!vec(probe.result[130],[130,126])&&!vec(probe.result[131],[131,123,122,77,76,1]),'原地补列已中断');
    let rejected=false;
    try{parse(show(probe.result.slice(0,131))+'(131,131,126)')}catch(e){rejected=e.message.includes('不能从对角种子')}
    ok(rejected,'旧第 132 列不得进入新版标准域');
    ok(trace(parse('I040'),2).log[0].regular===2,'末边仍须伸长');
    return 'BLMS v0.3 self-test OK';
}
const api={FS,parse,display,show,compare:cmp,isLimit,trace,selfTest};
if(typeof register_notation==='function')register_notation({
    id:'blms-basic-laver-matrix-system-v03',name:'Basic Laver Matrix System v0.3',simple_name:'BLMS 0.3',
    init:()=>[TOP,[]],display:{plain:display,from_display:parse},is_limit:isLimit,compare:cmp,FS,debug:api
});
if(typeof module==='object'&&module.exports)module.exports=api;
if(typeof require==='function'&&typeof module==='object'&&require.main===module)console.log(selfTest());
})();


/*
# BLMS v0.2 在 I040 下的无穷降链

2026-12-16　研究记录

**定理。** 在 BLMS v0.2 的可达矩阵中，开区间 $(\mathrm{I040}[1],\mathrm{I040}[2])$ 含有一条递归给出的无穷严格降链。正指标只需 $1,2,3,4$。因此这版矩阵系统的 I040 初段不良序，覆盖它的四列目标 $(0)(1,1)(2,1)(3,3,1)$ 也不良序。此结论只涉及这里的矩阵展开规则。

对应文件为 **BLMS-v0.2.ne-rewritten.js**，SHA-256 为

~~~text
46a435e1ce2cfbe1498f79213d9f30b36d4a9e29bec69982350b6442d1b9cac4
~~~

本证明按不设机器资源上限的数学规则。第 6 节给出可复算代码。矩阵长度和树深度在证明中分别计算。

## 1　约定和单步规则

列从 1 起编号，虚根 0。$K_i$ 是列 $i$ 选中的真祖先表，从远到近，最后一项是父亲。$H$ 表示树深度。第一个显示数字是父亲的深度，后续数字为其余选点的深度各加一，按从近到远写出。若 $K_i$ 正好选祖父和父亲，称该列为 A 列，显示为 $(b,b)$。A 列可以有旁支，父亲不必紧邻它。

设 $K_i=(a,v_0,\ldots,v_{d-2})$ 长为 $d$，再令 $v_{d-1}=i$。由 $a$ 往 $i$ 走前 $d$ 步，记 $u_0=a,\ldots,u_d$，切点是 $u_{d-1}$。末列 $N$ 发动展开时，删除 $N$，复制从其切点 $p$ 到 $N-1$ 的整块。第一块把末列的 $u_0,\ldots,u_{d-2}$ 分别送到 $v_0,\ldots,v_{d-2}$，下一块送到上一块中这些 $v_j$ 的正式像。早于 $a$ 的点固定。记当前块的正式像为 $\phi$。

逐个复制源列 $i$，重新使用该列自己的 $u,v$。第 $j$ 条边的要求宽度为 $H(\phi(u_{j+1}))-H(\phi(u_j))$，终点为 $i$ 时取 1。新祖先表从 $\phi(a)$ 开始。非末边从 $\phi(v_j)$ 起，按要求宽度借取当前块对应的常规族中仍在父链上的连续点，块外只取一个点。仅当边终点就是配对点且借到的段紧接写入位置时，缺额才在原地补出。其他缺额丢弃。先写补出的列，再写末边宽度那么多常规列。每写一列，下一列把它追加为最近祖先。第一常规列是 $\phi(i)$。

记 $T_j(t)$ 为先取 $[j]$、再用若干次 $[0]$ 截到总长 $t$。$[1]$ 只写第一新列，$[j]$ 在 $j\ge2$ 时写 $j-1$ 个完整块。下文每次截取都验证了有足够多列。正展开严格变小也可直接核对。第一新列只能从块外取祖先，故从近到远取到的是旧控制列所选祖先去掉最远点之后的子序列，再接若干更早的点。第一处不同必较小。删尾也严格变小。

## 2　递推条件和起点

用 $P_h$ 表示长度为 $N$ 的矩阵满足以下条件，其中 $h\ge5$。

* 末列的祖先表长度 $d\ge3$，最后两点记为 $b,q$。
* $q=N-1$，并且 $H(q)-H(b)=h$。
* $q$ 和末列的切点 $p$ 都是 A 列。

从 I040 输入以下操作串，得到 $X_5$。

~~~text
I040[2][2][1][2][0^8][2][0^2][1][2][0^17][1][1][2][0^19][1][4][1][2][0^13][2][0^80]
~~~

逐步计算得到 $N=131$，前 131 列在同一条父链上，$K_{131}=(18,75,\ldots,96,121,\ldots,125,130)$，长 29。因而 $p=46$，$b=125$，$q=130$。第 46、130 列分别是 $(45,45)$、$(129,129)$，所以 $P_5$ 成立。

对任意满足 $P_h$ 的项，置 $m=q+3h$，依次作

$$
T_2(q+h),\quad T_4(m),\quad [1],\quad [2],\quad
T_2(m+3h+1),\quad T_3(m+7h+5),\quad [1],\quad [1].
$$

下面证明所得项满足 $P_{h+1}$。这里的 $T_j$ 只缩写有限串普通展开，无需添加跳转操作。

## 3　前两步生成重复块

首个复制源为 A 列 $p$，其祖父、父亲移到 $b,q$，故两条要求宽度为 $(h,1)$。第一配对点是来源边终点本身，且 $q$ 就是当前末尾。于是允许补 $h-1$ 列。截到 $q+h$ 后得到

$$
K_{q+j}=(b,q,q+1,\ldots,q+j-1)\qquad(1\le j\le h).
$$

最后一列的切点为 $q$。其展开沿 $b$ 到 $q$ 的父链把 $b$ 至 $q$ 的父亲这 $h$ 个点，依次映到 $q,\ldots,q+h-1$。相邻点像的距离均为 1。复制 $q$ 得到 A 列，再复制 $q+1,\ldots,q+h-1$ 各得一列。下一块保持同样的相邻性，整个图样平移 $h$。取三块后删去最后 $h-1$ 列，即 $T_4(m)$。

以下改用相对列号，实际列 $m+t$ 写成 $t$。相对负号仍表示真实列。记 $[s:t]$ 为连续整数表 $s,s+1,\ldots,t$，若 $s>t$ 则为空。括号内各表直接拼接。此时相对列 $-3h,-2h,-h,0$ 都为 A 列，中间是连续父链，且

$$
K_{r+j}=(r-h,[r:r+j-1]),\qquad r=-h,-2h,\quad 1\le j<h.
$$

后续运算只需读到 $-3h$。记 $E(t)=([t:t+h-3],t+h-1)$，即 $h$ 个连续点中去掉倒数第二个。

## 4　中间三步

**第三步 $[1]$。** 复制 $-1$，仅把它原先选中的 $-2$ 替换为 $-1$，得到

$$
K_0=(-2h,E(-h)).
$$

**第四步 $[2]$。** 切点为 $-h-1$。块外区间 $[-2h:-h-2]$ 顺序送到 $E(-h)$。从固定点进入 $-2h$ 的边像长 $h+1$，进入 $-h-2$ 的边像长 2，其他相邻边像长 1。结果如下。

|源列|生成位置|新祖先表|
|---|---|---|
|$-h-1$|$0\le i\le h$|$(-3h,E(-h),[0:i-1])$|
|$-h$|$h+1$|$(-1,0)$|
|$-h+1,\ldots,-1$|$h+2\le i\le 2h+1$|$(-h,[h+1:i-1])$|

第一源列的末边恰好终止在 $-2h$，故写 $h+1$ 列，正式像是 0。下一源列取 $(-1,0)$，所以 $h+1$ 的父亲是 0，跳过了 $1,\ldots,h$ 这条旁支。

最后一组中，源列 $-3$ 的末边终止在 $-h-2$，写两列。其后的 $-2,-1$ 要求该宽度时都能从 $-3$ 的常规族借到这两个点。其余末边宽度均为 1。于是最后一组共写 $h$ 列，表中没有额外补列。相对末列为 $2h+1$。

**第五步 $T_2(m+3h+1)$。** 上表末列的切点为 0，区间 $[-h:-1]$ 顺序送到 $[h+1:2h]$。因 $h+1$ 的父亲是 0，进入 $-h$ 的边像长 $h+2$，此区间内各相邻边像长 1。依次复制 $0,\ldots,h$，其末边终点依次为 $-2h,\ldots,-h$。前 $h$ 个源列各写一列，最后一个写 $h+2$ 列，只需保留其第一列。于是

$$
K_i=(-3h,E(h+1),[2h+1:i-1]),\qquad 2h+1\le i\le3h+1.
$$

## 5　第二份副本如何恢复递推条件

**第六步 $T_3(m+7h+5)$。** 第五步的末列有 $2h$ 个选点，切点为 $-h-1$。要复制的块是 $[-h-1:3h]$，宽 $4h+2$。第一次复制的块外映射为

$$
f:[-3h:-h-2]\longrightarrow ([h+1:2h-2],[2h:3h]),
$$

按顺序逐个对应。除进入 $-3h$ 的边以外，唯一伸长的是进入 $-2h-2$ 的边，它的像从 $2h-2$ 跨到 $2h$，长 2。所有源列的最远选点均不早于 $-3h$，所以不使用进入 $-3h$ 的边。

为核对每个源列恰好写一列，下表给出其末边终点。终点等于源列自身时按规则取宽度 1。

|源列 $i$|末边终点|
|---|---|
|$-h-1$|$-2h$|
|$-h$|$i$|
|$-h+1\le i\le-1$|$i-h+1$|
|$0\le i\le h$|$-2h+i$|
|$h+1$|$i$|
|$h+2\le i\le 2h$|$i-2h$|
|$2h+1\le i\le3h$|$i-4h-1$|

这些终点均不等于 $-2h-2$。若一条非末边经过这个伸长位置，其配对点至少为 $-2h$，与终点不同，所以按 v0.2 规则舍去缺额。由源列顺序归纳，所有先写的常规族都长 1，父边保持单位长度，故上述检查也适用于后续的块内边。第一份的正式像为

$$
\phi_1(i)=i+4h+2\qquad(-h-1\le i\le3h).
$$

第二份的块外映射是 $\phi_1\circ f$。第一份保留了对应路径上的父子距离，故第二份作同样计算。只需取它开头三列，分别在 $7h+3,7h+4,7h+5$。其中 $7h+4$ 是 A 列，且

$$
K_{7h+5}=(6h+4,7h+4).
$$

这里 $6h+4$ 是第二块的 $-2h$ 的像，因为 $f(-2h)=2h+2$。从 $6h+3$ 至 $7h+4$ 的相对列连续构成父链。第一块最后这段来自 $2h+1,\ldots,3h$，第二块第一列的父亲是第一块末列，第二列的父亲是第二块第一列。

**第七步 $[1]$。** 切点为 $6h+5$。该列是第一块中 $2h+3$ 的像，其祖先表为

$$
(h+1,E(5h+3),6h+3,6h+4).
$$

复制它只把最后的 $6h+4$ 改为 $7h+4$。新末列的切点因此为 $2h+2$。这里从 $h+1$ 到 $2h+2$ 走的是第四步留下的右侧父链。

**第八步 $[1]$。** 源列 $2h+2$ 的祖先表由第五步给出，为 $(-3h,E(h+1),2h+1)$。这次 $[h+1:2h+1]$ 依次映到 $(E(5h+3),6h+3,7h+4)$。第一新列没有可多借的块内成员，得到

$$
\boxed{K_{7h+5}=(-3h,[5h+3:6h],6h+3,7h+4).}
$$

它有 $h+1$ 个选点，切点为 $-2h$，是保留的 A 列。父亲 $7h+4$ 也是 A 列。上面已查明从 $6h+3$ 到 $7h+4$ 为连续父链，故深度差正好是 $h+1$。这证明了 $P_{h+1}$。

恢复实际列号即得

$$
N_{h+1}=m+7h+5=N_h+10h+4,\qquad N_h=5h^2-h+11.
$$

每轮都是有限次合法展开，所有截取均为删尾，故 $X_5>X_6>X_7>\cdots$。从 $X_5$ 起始终保留前九列。前八列恰好是 I040[1]，第九列为 $(8,8)$，严格小于 I040[2] 的第九列 $(8,8,5)$。定理得证。

这个反例与沿单列复制谱系至多补一次相容。新一轮所用的两个 A 列分别来自之前保留的重复块和第二次复制，上一轮补出的列无需再次补列。

## 6　原 JS 复核

把以下代码保存到与 BLMS v0.2 同一目录，用 Node 执行。循环只检验有限轮，任意 $h$ 的论证在第 3 至 5 节。截取直接用数组前缀实现，与逐次 $[0]$ 相同。检查切点时向左找所需深度的最后一个点，即父链上的该祖先。

~~~js
const assert = require('node:assert/strict');
const {parse, FS, compare} = require('./BLMS-v0.2.ne-rewritten.js');

let X = parse('I040[2][2][1][2][0^8][2][0^2][1][2][0^17][1][1][2][0^19][1][4][1][2][0^13][2][0^80]');
function step(j) {
    const Y = FS(X,j);
    assert(compare(Y,X) < 0);
    X = Y;
}
function clip(j,t) {
    step(j);
    assert(X.length >= t);
    // 连续 [0] 只会删去尾列
    X = X.slice(0,t);
}
function sat(i) {
    const a = X[i-1];
    return a.length === 2 && a[0] === a[1];
}
for (let h = 5; h <= 60; h++) {
    const N = X.length, q = N-1, m = q+3*h;
    assert.equal(N,5*h*h-h+11);
    assert(sat(q));
    const last = X[q];
    assert.equal(last[0],X[q-1][0]+1);
    assert.equal(last[0]-last[1]+1,h);
    const cutHeight = last.at(-1)-1 + last.length-1;
    let p = q;
    while (p && X[p-1][0]+1 > cutHeight) p--;
    assert(p && sat(p) && X[p-1][0]+1 === cutHeight);
    if (h <= 10 || h%10 === 0) console.log({h,N,p,q});
    clip(2,q+h);
    clip(4,m);
    step(1);
    step(2);
    assert.equal(X.length,m+2*h+1);
    clip(2,m+3*h+1);
    clip(3,m+7*h+5);
    step(1);
    step(1);
    assert.equal(X.length,m+7*h+5);
    assert(sat(m-2*h) && sat(m+7*h+4));
}
~~~

## 7　v0.3 的修复及其范围

只保留相接的两条单位边。在 v0.2 的原地条件上再要求 $e=z=C.a$ 且 $C.u_1=C.v_0$。这里 $C$ 是末列的配对信息，$e,z$ 是被复制列的非末来源边终点及配对点。也就是说，来源边要接到控制列起点，控制列的第一次配对要恰好前进一条父边。检查在原树上进行，列本身不带额外标记。

例如 $S=(0)(1,1)(2,2)$ 的切点为 2，复制列 2 的来源边是 $0\to1$，控制列第一条边是 $1\to2$，所以仍能生成 $S[2]=L=(0)(1,1)(2,1)(3,3,1)$。所有 $S[n]$ 也不变，因为每一份都复制同一个原块。$L$ 及 $D_n=L[n][0]$ 的构造没有缺额。

**禁止补列的全域引理。** 从 $L$ 出发，v0.3 在任何一步都不会发生额外补列。严格地说，以下两个条件同时保持。

1. 至少有两个选点的列，若最远两个选点相邻，则该列是 A 列。
2. 任一列的选点表中，不会出现父子相邻且子为 A 列的两个点。

$L$ 的四张表依次为 $(0),(0,1),(0,2),(0,2,3)$，直接符合。

假定展开前两条件成立。若某非末配对要补列，控制列的最远两选点相邻，依 1 它是 A 列。设它们为 $a,p$，于是 $p$ 就是切点。所有复制源均在 $p$ 的子树内，因为 $p$ 是末列的父亲，读到末列之前从未退出这棵子树。被复制列的配对点 $z=a$ 后面不可能再有别的非末配对点，否则那个点的像也要占用后续位置，借到的连续段无法紧邻写入位置。因此 $a$ 是该源列的父亲。由 $e=z$ 可知其来源路径到父亲为止没有跳点，故最远两选点相邻，依 1 这个源列是 A 列。它又是 $p$ 子树中父亲为 $a$ 的唯一节点，必为 $p$。于是控制列选了父子 $a,p$ 且 $p$ 是 A 列，违反 2。故本次所有块均不补列。

以下按块内顺序和块序归纳，验证两条件的保持性。父链上的正式像严格保序。原先隔有中间点的两个选点，其间至少保留一个中间祖先的正式像。较早点的族在中间点的正式像之前结束，块外点又只能取一个，故借连续成员也不会消灭该间隔。

* 原列只有一个选点时只写一个同类点。原列最远两点有间隔时，复制后最远两点仍有间隔。原列为 A 列时，末边长为 1。若其最远两点的像相邻，对应需求正好为 1，仍写唯一的 A 列。否则新列最远两点有间隔。这证明 1，也说明新 A 列只会来自原 A 列，且一定是单成员族。
* 若新选点表中相邻父子的后者为 A 列，它不能是续写成员，也不能是本列族内新追加的前一成员，因为 A 列所在的族只有一个成员。于是它只能是某个原选点的首像。相邻性要求原选点与其前一选点已相邻。若这个点在块内，它也必须原为 A 列，违反旧条件 2。若两点均固定，同样违反旧条件 2。若后一选点是块外被移动的点，固定段和移动段交界必拉开距离。两者都被移动时，它们的像来自控制列选点表或该表在前一块中的正式像。首块由旧条件 2 排除。后续块中，表上相邻且以 A 结尾的一对，在前一块也须是相邻且以 A 结尾的一对，逐块回溯同样不可能。故 2 保持。

这也说明为何不能把“末边可以增长”与“补列可以发生”混为一谈。例如 $D_4[2]$ 仍把第 7 列复制成两列，完全由末边的宽度 2 产生。

**旧反例在何处中断。** 第 2 节的 $X_5$ 在 v0.3 中仍可达。v0.2 的 $X_5[2]$ 开头复制第 46 列，需求为 $(5,1)$，额外补出 4 列。实际起始五列如下。

~~~text
(130,126)(131,131,126)(132,132,131,126)
(133,133,132,131,126)(134,134,133,132,131,126)
~~~

这次 $e=z=45$，控制列起点却是 18。v0.3 把四格缺额舍去。第 131 列仍是 $(130,126)$，第 132 列变成 $(131,123,122,77,76,1)$。每个 $X_5[n]$ 的新版结果都小于旧 $X_6$ 及全部后续旧项，因为当 $n\ge2$ 时第 132 列已经较小，$n=1$ 的结果只有 131 列，$n=0$ 更短。

同一节点的各基本项按前缀嵌套，较长者可以删尾至较短者。两条可达路径首次分叉时，从较长者下降，若还保留较短者前缀就能删尾到它，若离开这个前缀则必先经过它，因为一步只能改动末列及其后。由两条路径剩余长度和归纳，同根可达项中字典序较大者总可以下降到较小者。对角种子彼此也能删尾。因此上述落在 $X_5$ 与它所有基本项之间的旧项，在 v0.3 中换其他路径也不能到达。

**尚未解决。** 这只排除了依赖额外补列的机制。普通常规族可以无界增长，缺额被舍弃又可改变后续切点。目前没有证明 v0.3 的 I040 良序，也没有证明更高层的序型。

*/
