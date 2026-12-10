"""Finite differential checks of the prose proof; no external dependencies."""
from itertools import combinations, product
from random import Random

def subs(s):
    return [frozenset(t) for i in range(len(s)+1) for t in combinations(sorted(s),i)]
def frame(n, edges):
    copies = {frozenset(e):m for e,m in edges}
    pts=[]
    for y in subs(range(n))[1:]:
        for H in subs([e for e in copies if e<=y]):
            k = copies[y] if H==frozenset([y]) else 1
            pts.extend((y,H,j) for j in range(k))
    suc=[[j for j,(z,f,_) in enumerate(pts) if z<=y and f<=h] for y,h,_ in pts]
    return pts,suc,copies
def box(R,X): return {z for z,S in enumerate(R) if all(x in X for x in S)}
def dia(R,X): return {z for z,S in enumerate(R) if any(x in X for x in S)}
def cycle(R,G,cells):
    W=set(range(len(R))); v=G.copy()
    for cell in cells: v &= dia(R,G&cell)
    return G & box(R,(W-G)|v)
def ept(P): return {next(iter(y)):i for i,(y,H,j) in enumerate(P) if len(y)==1 and not H}
def attempt(S,T,rng,force):
    P,R,C=S; V,U,E=T; W=set(range(len(P))); ep=ept(P)
    X=sorted(ept(V)); colors=[rng.choice(X) for _ in P]
    if force:
        for i,w in ep.items(): colors[w]=X[i%len(X)]
    A={i:{w for w in W if colors[w]==i} for i in X}
    if force:
        # Make all worlds in a coordinate use one of that coordinate's endpoint colors.
        for w,(y,_,_) in enumerate(P):
            if w not in ep.values(): colors[w]=colors[ep[min(y)]]
        A={i:{w for w in W if colors[w]==i} for i in X}
    c=lambda h:frozenset(colors[ep[u]] for u in h)
    mark=set(ep.values()) if force else {w for w in W if rng.randrange(2)}
    G={w for w,(y,H,_) in enumerate(P) if H==frozenset([y])} if force else {w for w in W if rng.randrange(2)}
    labels={e:[((j if force else rng.randrange(m))%m) for y,H,j in P] for e,m in E.items()}
    cv={i:dia(R,box(R,A[i])) for i in X}
    cert={}; good={}; qe={}
    for e,m in E.items():
        cols=[{w for w in W if labels[e][w]==j} for j in range(m)]
        ub=box(R,set.union(*(A[i] for i in e)))
        for i in e:
            ri=mark&A[i]
            ub &= box(R,(W-ri)|box(R,A[i]))
            ub &= box(R,(W-G)|dia(R,ri))
        qe[e]=dia(R,cycle(R,G,cols)&ub)
        for h in C:
            cp={w for w,(y,H,_) in enumerate(P) if y==h and H==frozenset([h])}
            rep=not ((set(R[next(iter(cp))])-cp)&G) and cp<=ub and all(cp&G&cell for cell in cols)
            good[h,e]=rep
            if rep: assert c(h)==e
        for w,(y,H,_) in enumerate(P):
            assert (w in qe[e]) == any(good[h,e] for h in H)
    images=[]
    for w,(y,H,_) in enumerate(P):
        I=c(y); F=frozenset(e for e in E if any(good[h,e] for h in H))
        assert {i for i in X if w in cv[i]}==I
        j=labels[I][w] if F==frozenset([I]) else 0
        images.append(V.index((I,F,j)))
    for w in W: assert {images[t] for t in R[w]}==set(U[images[w]])
    return sum(map(len,qe.values())),sum(len(s) for s in R)
def guarded_sep(n,m,required,labels):
    P,R,_=frame(n,[(tuple(range(n)),m)])
    W=set(range(len(P))); ep=ept(P)
    # Cells form an exhaustive propositional partition; the last folds surplus colors.
    A=[{w for w,(y,_,_) in enumerate(P) if min(required-1,min(y))==i} for i in range(required)]
    D=set.intersection(*(dia(R,box(R,a)) for a in A))
    G={w for w,(_,H,_) in enumerate(P) if H}
    L=[{w for w,(_,_,j) in enumerate(P) if j%labels==k} for k in range(labels)]
    return bool(cycle(R,G&D,L))
if __name__=='__main__':
    rng=Random(20261208)
    test=[frame(2,[((0,),3),((0,1),3)]),
          frame(3,[((0,1),3),((1,2),2),((0,1,2),2)]),
          frame(3,[((0,),2),((0,1),3),((2,),2)]),
          frame(2,[((0,1),2)]),
          frame(1,[((0,),3)])]
    tests=positives=arrows=0
    for S,T in product(test,repeat=2):
        for trial in range(30):
            p,a=attempt(S,T,rng,trial==0); positives+=p; arrows+=a; tests+=1
    assert positives>0
    print(f"{tests} source/target/model runs, {positives} positive edge-test incidences, {arrows} source arrow checks")
    for n in range(1,6):
        for r in range(1,6):
            assert guarded_sep(n,2,r,2)==(n>=r)
    for n in range(1,4):
        for m in range(2,6):
            assert guarded_sep(n,m,2,3)==(n>=2 and m>=3)
    print("37 separator boundary cases passed; random seed 20261208")
