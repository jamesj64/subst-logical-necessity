// Run with Node: node research/check-hyperedge-towers.mjs
// Finite regression checks, NOT a decision procedure or a formal proof.
function assert(x, msg) { if (!x) throw new Error(msg); }
const range=n=>Array.from({length:n},(_,i)=>i);
const subset=(a,b)=>(a & b)===a;
function frame(n, edges) {
  const W=[], lookup=new Map(), key=(y,L,d)=>[y,...L,d].join("/");
  for (let y=1; y<1<<n; ++y) {
    function visit(L) {
      if (L.length<edges.length) {
        const e=edges[L.length], max=subset(e.v,y)?e.m.length:0;
        for(let l=0;l<=max;l++) visit([...L,l]);
      } else {
        const pos=range(L.length).filter(i=>L[i]), e=pos.length===1?pos[0]:-1;
        const elementary=e>=0 && edges[e].v===y ? e : -1;
        const count=elementary<0?1:edges[e].m[L[e]-1];
        for(let d=0;d<count;d++) {lookup.set(key(y,L,d),W.length);W.push({y,L,d,e:elementary});}
      }
    }
    visit([]);
  }
  const S=W.map(x=>range(W.length).filter(i=>subset(W[i].y,x.y) && W[i].L.every((l,e)=>l<=x.L[e])));
  return {n,edges,W,S,lookup,key};
}
function verify(F,T,V){
  const {W,S}=F, N=W.length, {C,mark,G,D}=V, w=range(N), bits=range(T.n);
  const all=(i,f)=>S[i].every(f), some=(i,f)=>S[i].some(f);
  const P=bits.map(k=>w.map(i=>some(i,j=>all(j,t=>C[t]===k))));
  const qs=T.edges.map((e,a)=>{
    const colors=bits.filter(k=>subset(1<<k,e.v)), levels=range(e.m.length);
    const R=w.map(i=>subset(1<<C[i],e.v) &&
      (!mark[i]||!colors.includes(C[i])||all(i,t=>C[t]===C[i])) &&
      levels.every(k=>!G[a][k][i]||(
        colors.every(c=>some(i,t=>mark[t] && C[t]===c)) &&
        range(e.m[k]).every(d=>some(i,t=>G[a][k][t] && D[a][k][t]===d)) &&
        (k===0 || some(i,t=>G[a][k-1][t])) &&
        levels.every(q=>q<=k||all(i,t=>!G[a][q][t])))));
    const B=w.map(i=>all(i,t=>R[t]));
    return levels.map(k=>w.map(i=>some(i,t=>G[a][k][t]&&B[t])));
  });
  const f=w.map(i=>{
    const y=bits.reduce((s,k)=>s|(P[k][i]?1<<k:0),0);
    const L=qs.map(q=>q.reduce((l,qk,k)=>qk[i]?k+1:l,0));
    const pos=range(L.length).filter(a=>L[a]);
    const a=pos.length===1 && T.edges[pos[0]].v===y ? pos[0] : -1;
    const d=a<0?0:D[a][L[a]-1][i];
    const t=T.lookup.get(T.key(y,L,d));
    assert(t!==undefined,"ill-defined target point");
    return t;
  });
  for (const i of w) {
    const actual=new Set(S[i].map(j=>f[j])), expect=T.S[f[i]];
    assert(actual.size===expect.length&&expect.every(t=>actual.has(t)),"cone mismatch at "+i);
  }
  return f;
}
const E=(v,...m)=>({v,m});
const five=frame(1,[E(1,2,2)]);
const vals=mask=>range(5).map(i=>(mask>>i)&1);
let onto=0;
for(let g1=0;g1<32;g1++) for(let g2=0;g2<32;g2++) for(let b=0;b<32;b++){
  const label=vals(b);
  const f=verify(five,five,{C:vals(0),mark:vals(31),G:[[vals(g1),vals(g2)]],D:[[label,label]]});
  if(new Set(f).size===5) onto++;
}
assert(onto>0,"exhaustive tests never realized full tower");
const T=frame(2,[E(3,2,3),E(2,2),E(1,2)]);
const F=frame(3,[E(3,2,3),E(6,3,3),E(2,2),E(5,2)]);
const color=[0,1,0];
const cols=y=>color.reduce((s,k,i)=>s|((y>>i&1)?1<<k:0),0);
const C=F.W.map(x=>color[range(3).find(i=>x.y>>i&1)]);
const mark=F.W.map(x=>x.L.every(l=>l===0)&&(x.y&(x.y-1))===0);
function fresh() {
  const G=T.edges.map(e=>e.m.map((_,k)=>F.W.map(x=>
    x.e>=0 && cols(F.edges[x.e].v)===e.v && x.L[x.e]===k+1)));
  const D=T.edges.map(e=>e.m.map(m=>F.W.map(x=>x.d%m)));
  return {C:[...C],mark:[...mark],G,D};
}
assert(new Set(verify(F,T,fresh())).size===T.W.length,"baseline not onto");
let seed=20261209;
const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n);};
for(let t=0;t<256;t++){
  const v=fresh();
  for(let s=0;s<1+t%25;s++){
    const i=rnd(F.W.length),a=rnd(T.edges.length),k=rnd(T.edges[a].m.length);
    switch(rnd(4)){
      case 0:v.C[i]=rnd(T.n);break;
      case 1:v.mark[i]=!v.mark[i];break;
      case 2:v.G[a][k][i]=!v.G[a][k][i];break;
      case 3:v.D[a][k][i]=rnd(T.edges[a].m[k]);break;
    }
  }
  verify(F,T,v);
}
const report={exhaustiveValuations:32768,ontoFivePointTower:onto,mixedSourceWorlds:F.W.length,mixedTargetWorlds:T.W.length,mixedValuations:257,pointwiseConeChecks:32768*5+257*F.W.length};
console.log(report);