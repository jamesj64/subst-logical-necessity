"""Differential checks for research/stacked-singletons.md (stdlib, deterministic).

Posets are represented by an explicitly topologically ordered list of
strict-lower masks. Modal truth is evaluated by enumerating actual successors.
A local check constructs the actual bounded-morphism image of every cone.
"""
from itertools import product
from random import Random


def bit(i): return 1 << i
def inds(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x

class Frame:
    def __init__(self, pred, mult):
        self.pred = tuple(pred)
        self.n = len(pred)
        self.full = bit(self.n)-1
        self.mn = [i for i,d in enumerate(pred) if not d]
        self.mnmask = sum(bit(i) for i in self.mn)
        self.non = [p for p in range(self.n) if p not in self.mn]
        self.down = [d | bit(i) for i,d in enumerate(pred)]
        self.who = {self.down[p]:p for p in self.non}
        self.m = {p:mult[p] for p in self.non}
        assert self.n>0 and all(m>=2 for m in self.m.values())
        assert all(d & ~((1<<p)-1)==0 for p,d in enumerate(pred))
        assert all(self.down[q] & ~self.down[p]==0 for p in self.non for q in inds(pred[p]))
        self.ids = [D for D in range(1,bit(self.n))
                    if all(d & ~D == 0 for p,d in enumerate(pred) if D&bit(p))]
        self.W = [(D,j) for D in self.ids for j in range(self.m[self.who[D]] if D in self.who else 1)]
        self.num = {w:i for i,w in enumerate(self.W)}
        self.nw = len(self.W)
        self.all = bit(self.nw)-1
        self.succ = [sum(bit(j) for j,(Ds,_) in enumerate(self.W) if Ds & ~D == 0) for D,_ in self.W]
    def dia(self,S):
        return sum(bit(i) for i,s in enumerate(self.succ) if s&S)
    def box(self,S):
        return self.all ^ self.dia(self.all ^ S)
    def cy(self,G,cells):
        both=self.all
        for c in cells: both &= self.dia(G & c)
        return G & self.box((self.all ^ G) | both)

def audit(src,tgt,colors,guards,labels,expected=None):
    M = sum(bit(p) for p in tgt.mn)
    P={i:src.dia(src.box(sum(bit(w) for w,c in enumerate(colors) if c==i))) for i in tgt.mn}
    ecolors={q:colors[src.num[(bit(q),0)]] for q in src.mn}
    E={}; Q={}; G={}
    for p in tgt.non:
        exact=src.all; banned=0; preds=src.all
        for i,pi in P.items(): exact &= pi if tgt.down[p]&bit(i) else src.all ^ pi
        for q in tgt.non:
            if not tgt.down[p]&bit(q): banned |= guards[q]
            elif q != p: preds &= Q[q]
        G[p] = guards[p] & exact & src.box(src.all ^ banned) & preds
        cells = [sum(bit(w) for w,j in enumerate(labels[p]) if j==k) for k in range(tgt.m[p])]
        E[p] = src.cy(G[p],cells)
        Q[p] = src.dia(E[p])

    f={}; wp=[]
    for w,(D,num) in enumerate(src.W):
        cols=sum(bit(i) for i,pi in P.items() if pi & bit(w))
        assert cols==sum(bit(i) for i in {ecolors[q] for q in src.mn if D&bit(q)})
        I=cols|sum(bit(p) for p in tgt.non if Q[p]&bit(w))
        assert I in tgt.ids
        if D in f:assert f[D]==I
        f[D]=I
        rank=labels[tgt.who[I]][w] if I in tgt.who else 0
        wp.append(tgt.num[(I,rank)])
        if expected is not None:assert I==expected[D]
    localized=0
    for w,(D,_) in enumerate(src.W):
        for p in tgt.non:
            if not Q[p]&bit(w):continue
            # The *same* principal world-coordinate must realize all labels at the exact image.
            def marks(J):
                return {labels[p][k] for k,(dk,_) in enumerate(src.W) if dk==J and E[p]&bit(k)}
            assert any(J & ~D == 0 and f[J]==tgt.down[p] and len(marks(J))==tgt.m[p]
                       for J in src.who)
            localized+=1
        mapped=sum(bit(x) for x in {wp[t] for t in inds(src.succ[w])})
        assert mapped == tgt.succ[wp[w]]
    for D in src.ids:
        for K in src.ids:
            assert f[D|K] == (f[D] | f[K])
    return src.nw, localized, len(src.ids)**2

def random_case(rng,n):
    pred=[]
    for i in range(n):
        val=0
        for q in range(i):
            if rng.randrange(3)==0:val |= bit(q)|pred[q]
        pred.append(val)
    return Frame(pred,[rng.randrange(2,5) for _ in pred])

def marked(tgt,parts):
    # Take disjoint unions of (possibly overlapping) target cones, using fresh local IDs.
    pred=[]; orig=[]; ms=[]
    for mask in parts:
        rel={}
        for q in inds(mask):
            rel[q]=len(orig);orig.append(q)
            pred.append(sum(bit(rel[t]) for t in inds(tgt.pred[q])))
            ms.append(tgt.m.get(q,2))
    src=Frame(pred,ms)
    colors=[orig[next(i for i in src.mn if D & bit(i))] for D,_ in src.W]
    guards={p:0 for p in tgt.non}
    labels={p:[0]*src.nw for p in tgt.non}
    for w,(D,j) in enumerate(src.W):
        if D in src.who:
            p=orig[src.who[D]]; guards[p]|=bit(w);labels[p][w]=j
    expect={D:sum(bit(p) for p in {orig[q] for q in inds(D)}) for D in src.ids}
    return src,colors,guards,labels,expect

def main():
    rng=Random(594002)
    cases=worlds=loc=unions=0
    def record(result):
        nonlocal cases,worlds,loc,unions
        cases+=1;a,b,c=result;worlds+=a;loc+=b;unions+=c
    for pred in ([0], [0,0], [0,1,3], [0,1,1,7], [0,0,3,1,15],
                 [0,0,0,3,6], [0,0,0,3,6,31]):
        T=Frame(pred,[2+(i%3) for i in range(len(pred))])
        maxima=[p for p in range(T.n) if all(not d & bit(p) for d in T.pred)]
        for pieces in [[T.full], [T.down[p] for p in maxima],
                       [T.full,T.down[maxima[0]]]]:
            S,C,G,L,X=marked(T,pieces)
            record(audit(S,T,C,G,L,X))
            for _ in range(24):
                # Change endpoint/nonendpoint colors, named guards and copy labels independently.
                c=C[:];g=G.copy();l={p:x[:] for p,x in L.items()}
                for _ in range(1+rng.randrange(4)):
                    w=rng.randrange(S.nw)
                    if not T.non or rng.randrange(3)==0: c[w]=rng.choice(T.mn)
                    else:
                        p=rng.choice(T.non)
                        if rng.randrange(2):g[p]^=bit(w)
                        else:l[p][w]=rng.randrange(T.m[p])
                record(audit(S,T,c,g,l))
    for _ in range(600):
        S=random_case(rng,rng.randint(1,5));T=random_case(rng,rng.randint(1,5))
        colors=[rng.choice(T.mn) for _ in S.W]; guards={p:rng.getrandbits(S.nw) for p in T.non}
        labels={p:[rng.randrange(T.m[p]) for _ in S.W] for p in T.non}
        record(audit(S,T,colors,guards,labels))
    print(f'{cases} tested models; {worlds} complete world-back checks; {loc} positive detections checked for exact localized label coverage; {unions} binary ideal-union checks')
if __name__=='__main__':main()
