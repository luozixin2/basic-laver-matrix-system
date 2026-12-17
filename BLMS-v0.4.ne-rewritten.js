/* Basic Laver Matrix System (BLMS) v0.4 试验版  ·  2026-12-17
 * 可直接导入 NE-rewritten 自定义记号。无外部依赖。
 * Limit[n] 取下列三角种子的前 n 列，Limit[0] 为空。
 * (0)(1,1)(2,2,1)(3,3,2,1)(4,4,3,2,1)...
 * 第 i 列（从 1 数）选全体真祖先，包括虚根。列的显示规则与 v0.3 相同。
 *
 * 对每个非空有限项仍按 v0.3 的同一条规则展开。标准性从三角种子起算。
 * S = Limit[3][1] = Limit[3][2] = (0)(1,1)(2,2)，L = S[2]。
 * I030、I040 和 Dn 保留原义，Dn = L[n][0]，n>=2。
 * 对 n>=2，Limit[3][n] 是旧版 n+1 列的对角种子。旧版有限项恰为
 * 新版 Limit[3] 的全部真后代。这不证明任一版本的整体良序或序型。
 * 本文件保留对旧反例入口的回归测试，v0.3 原文件末注另载相关论证。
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
const fullColumn=h=>[h,...Array.from({length:h},(_,j)=>h-j)];
const triangle=n=>{
    n=nat(n);limit(n*(n+1)/2<=2500000);
    return Array.from({length:n},(_,h)=>fullColumn(h));
};
const oldS=()=>expand(triangle(3),1);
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
    if(X===TOP)return triangle(n);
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
    // 从 m 列三角种子开始。首次不同时右段必先删掉，可省去其构造。
    // 这样显式输入很长但列很短的旧项时，不必生成平方大小的初表。
    let X=[],r=0;
    for(;r<m;r++){
        const col=fullColumn(r);
        X.push(col);
        if(vec(col,T[r])!==0)break;
    }
    while(r<m){
        while(r<m&&vec(X[r],T[r])===0){charge(X[r].length+1);r++}
        if(r===m)break;
        ok(vec(X[r],T[r])>0,'该矩阵不能从三角种子展开得到');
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
    else if(head==='S')X=oldS();
    else if(head==='L'||head==='I0')X=expand(oldS(),2);
    else if(/^I0[1-9]\d*0$/.test(head)||/^D[1-9]\d*$/.test(head)){
        const n=nat(head[0]==='D'?head.slice(1):head.slice(2,-1));
        ok(n>=2,'层号从 2 开始');
        X=expand(expand(oldS(),2),n,null,charge).slice(0,-1);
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
        ['Limit[3]','(0)(1,1)(2,2,1)'],
        ['Limit[4]','(0)(1,1)(2,2,1)(3,3,2,1)'],
        ['Limit[5]','(0)(1,1)(2,2,1)(3,3,2,1)(4,4,3,2,1)'],
        ['Limit[3][1]','(0)(1,1)(2,2)'],
        ['Limit[3][2]','(0)(1,1)(2,2)'],
        ['Limit[3][2][2]','(0)(1,1)(2,1)(3,3,1)'],
        ['Limit[4][3]','(0)(1,1)(2,2,1)(3,3,2)(4,4,3)'],
        ['S[3]','(0)(1,1)(2,1)(3,3,1)(4,1)(5,5,1)(6,6,5,1)(7,7,6,5,1)'],
        ['Limit[3][3][1^5]','(0)(1,1)(2,2)(2,1)'],
        ['I020','(0)(1,1)(2,1)(3,3)'],
        ['I030','(0)(1,1)(2,1)(3,3)(4,3)(5,5)'],
        ['I040','(0)(1,1)(2,1)(3,3)(4,3)(5,5)(6,5)(7,7)'],
        ['I030[1][2]','(0)(1,1)(2,1)(3,3)(4,3)(5,1)(6,6,1)(7,7,6,1)(8,8,7,6,1)(6,6)(7,6)']
    ];
    for(const [t,s] of tests)ok(show(parse(t))===s&&show(parse(s))===s,t);
    for(let k=2;k<=16;k++){
        const T=FS(TOP,k);
        ok(!cmp(FS(T,0),FS(TOP,k-1)),'三角种子删尾');
        ok(!cmp(FS(T,1),FS(T,2)),'单列首份');
        for(let n=2;n<=16;n++){
            const Y=FS(T,n);
            const B=Array.from({length:k+n-2},(_,i)=>[i,...Array.from(
                {length:Math.min(i,k-2)},(_,j)=>i-j)]);
            ok(!cmp(Y,B)&&!cmp(Y,parse(show(Y))),'连续选点 '+k+' '+n);
        }
    }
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
    try{parse(show(V)+'(44,44,41,40,29)')}catch(e){refused=e.message.includes('不能从三角种子')}
    ok(refused,'旧降链首项必须不可达');
    ok(trace(parse('S'),2).log[0].spill===1,'S 的原地延长');
    const A=parse('I040[2][2][1][2][0^8][2][0^2][1][2][0^17][1][1][2][0^19][1][4][1][2][0^13][2][0^80]');
    const probe=trace(A,2),r=probe.log[0];
    ok(A.length===131&&probe.control.p===46&&r.spill===0&&r.discard===4,'v0.2 反例的切点');
    ok(!vec(probe.result[130],[130,126])&&!vec(probe.result[131],[131,123,122,77,76,1]),'原地补列已中断');
    let rejected=false;
    try{parse(show(probe.result.slice(0,131))+'(131,131,126)')}catch(e){rejected=e.message.includes('不能从三角种子')}
    ok(rejected,'旧第 132 列不得进入新版标准域');
    ok(trace(parse('I040'),2).log[0].regular===2,'末边仍须伸长');
    return 'BLMS v0.4 self-test OK';
}
const api={FS,parse,display,show,compare:cmp,isLimit,trace,selfTest};
if(typeof register_notation==='function')register_notation({
    id:'blms-basic-laver-matrix-system-v04',name:'Basic Laver Matrix System v0.4',simple_name:'BLMS 0.4',
    init:()=>[TOP,[]],display:{plain:display,from_display:parse},is_limit:isLimit,compare:cmp,FS,debug:api
});
if(typeof module==='object'&&module.exports)module.exports=api;
if(typeof require==='function'&&typeof module==='object'&&require.main===module)console.log(selfTest());
})();
