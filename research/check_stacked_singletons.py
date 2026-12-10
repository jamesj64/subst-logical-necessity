"""Finite differential audit of the stacked singleton proof (standard library only).

At every tested world compare modal Q-detectors with their singleton projections;
then compare the actual set of successor images with the target successor set.
This is not a proof of the unbounded construction or of leastness.
"""
from itertools import product
import random,sys
from collections import namedtuple
from functools import lru_cache

class Frame:
    def __init__(self, heights):
        self.h=tuple(heights)
        self.W=[]
        for cs in product(*[range(-1,h+1) for h in heights]):
            if not any(k>=0 for k in cs):continue
            proper=sum(k>=0 for k in cs)==1 and max(cs)>0
            self.W.extend((cs,b) for b in range(2 if proper else 1))
        self.W=tuple(self.W)
        self.by={w:i for i,w in enumerate(self.W)}
        self.succ=tuple({j for j,(ds,_) in enumerate(self.W) if all(d<=c for d,c in zip(ds,cs))} for cs,_ in self.W)
        self.all=set(range(len(self.W)))
        self.ends=[self.by[(tuple(0 if p==i else -1 for p in range(len(heights))),0)] for i in range(len(heights))]
    def dia(self,a):return {w for w,s in enumerate(self.succ) if s&a}
    def box(self,a):return self.all-self.dia(self.all-a)
    def cy(self,g,b):return g & self.box((self.all-g) | (self.dia(g&b)&self.dia(g-b)))

def stage_tests(f,s,b):
    """levels 1..d, the markers s[j] and common copy bit b"""
    stages=[]
    for k in range(len(s)):
        higher=set().union(*s[k+1:]) if k+1<len(s) else set()
        g=s[k] & f.box(f.all-higher)
        if k:g&=f.dia(stages[-1])
        stages.append(f.cy(g,b))
    return stages

def audit(src,tgt,c_at,flags,b,check_surj_top=False):
    # Colors of source vertices; arbitrary colors at nonendpoints do not affect P_i.
    types=range(len(tgt.h))
    colors=[c_at[i] for i in src.ends]
    P=[src.dia(src.box({v for v,c in enumerate(c_at) if c==i})) for i in types]
    D=[P[i]-set().union(*(P[j] for j in types if j!=i)) for i in types]
    W=stage_tests(src,flags,b)
    Q=[[src.dia(D[i]&W[k]) for k in range(tgt.h[i])] for i in types]
    maps=[]
    for z,(cs,_) in enumerate(src.W):
        coords=[]
        for i in types:
            present=[p for p,k in enumerate(cs) if k>=0 and colors[p]==i]
            assert bool(present)==(z in P[i])
            levels=[k+1 for k,q in enumerate(Q[i]) if z in q]
            assert levels==list(range(1,len(levels)+1))
            for k,q in enumerate(Q[i]):
                local=any(any(y in W[k] for y in src.succ[z] if [p for p,j in enumerate(src.W[y][0]) if j>=0]==[p0]) for p0 in present)
                assert (z in q)==local
            coords.append(len(levels) if present else -1)
        proper=sum(k>=0 for k in coords)==1 and max(coords)>0
        maps.append(tgt.by[(tuple(coords),int(proper and z in b))])
    for z,succ in enumerate(src.succ):
        image={maps[y] for y in succ}
        assert image==tgt.succ[maps[z]], (src.W[z], tgt.W[maps[z]],image^tgt.succ[maps[z]])
    if check_surj_top:
        assert set(maps)==tgt.all
    return len(maps)

def mask(n,m):return {k for k in range(n) if m>>k&1}

def main():
    counter=0; worldchecks=0
    f=Frame((2,)); n=len(f.W)
    assert n==5
    for g1,g2,bit in product(range(2**n),repeat=3):
        worldchecks+=audit(f,f,[0]*n,[mask(n,g1),mask(n,g2)],mask(n,bit))
        counter+=1
    rng=random.Random(3841027); mixed=0
    for it in range(800):
        heights=[rng.randrange(4) for _ in range(rng.randrange(1,5))]
        tgt_h=[rng.randrange(4) for _ in range(rng.randrange(1,4))]
        src,tgt=Frame(heights),Frame(tgt_h);n=len(src.W)
        c=[rng.randrange(len(tgt_h)) for _ in src.W]
        flags=[mask(n,rng.getrandbits(n)) for _ in range(max(tgt_h))]
        b=mask(n,rng.getrandbits(n))
        worldchecks+=audit(src,tgt,c,flags,b);mixed+=1
    for heights in [(2,), (3,1), (2,0,1), (1,2,3)]:
        src=Frame(heights); D=max(heights)
        c=[next(i for i,lvl in enumerate(x) if lvl>=0) for x,_ in src.W]
        flags=[{n for n,(x,_) in enumerate(src.W) if sum(k>=0 for k in x)==1 and max(x)==j} for j in range(1,D+1)]
        b={n for n,(_,v) in enumerate(src.W) if v==1}
        worldchecks+=audit(src,src,c,flags,b,True)
        assert stage_tests(src,flags,b)[-1]     # explicit nested countermodel
    print(f'{counter} exhaustive five-world valuations; {mixed} deterministic multi-vertex tests; four onto marked models; {worldchecks} world-image/back checks')
if __name__=='__main__':main()
