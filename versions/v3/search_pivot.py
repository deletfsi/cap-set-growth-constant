"""Search a binary pivot window. The integer table is the witness.
Usage: python3 search_pivot.py 4 10 > candidate.json
"""
from itertools import combinations
from collections import defaultdict
from fractions import Fraction
from math import gcd
import sys,json
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix

def mass(m,w,H,t):
    r=m
    a=1
    for j in range(w):
        if H>>j&1:
            a*= (2**r-1)*2**(m+1-r)
            r-=1
        else:
            a*=2**(m-r+(j>t))
    return a

def solve(m,w,k,sec=120):
    # Vertices at ranks k and k+1. Arcs are incidences. A directed
    # 3-cycle of facets must share a (k-1)-face, as the upper ends differ.
    edges=[];cost=[];vertices=defaultdict(list);lookup={}
    for K in combinations(range(w),k):
        H=sum(2**i for i in K)
        for t in range(w):
            if H>>t&1:continue
            a=len(edges)
            vertices[H].append(a);vertices[H+2**t].append(a)
            edges.append((H,t));lookup[H,t]=a
            cost.append(mass(m,w,H,t))
    constraints=[(v,1)for v in vertices.values()]
    # Add violated triangles until the incumbent is valid.
    factors=gcd(*cost)
    c=-np.array([x//factors for x in cost],float)
    keep=set()
    for iteration in range(80):
        IJ=[(i,j)for i,(a,_)in enumerate(constraints)for j in a]
        M=coo_matrix((np.ones(len(IJ)),tuple(zip(*IJ))),shape=(len(constraints),len(cost)))
        q=milp(c,integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(M,-np.inf,[t for a,t in constraints]),
               options={'time_limit':sec,'mip_rel_gap':0,'presolve':True})
        if q.x is None:raise ValueError(q.message)
        active={edges[i][0]:edges[i][1]for i,x in enumerate(q.x)if x>0.5}
        U={x+2**t for x,t in active.items()}
        assert len(active)==len(U)==int((q.x>0.5).sum())
        neigh={x:[(x+2**t)^2**i for i in range(w) if x>>i&1 and ((x+2**t)^2**i)in active] for x,t in active.items()}
        new=set()
        for a,V in neigh.items():
            for b in V:
                for d in neigh[b]:
                    if a in neigh[d]:
                        new.add(tuple(sorted(lookup[z,active[z]]for z in (a,b,d))))
        if not new:
            s=sum(mass(m,w,x,t)for x,t in active.items())
            print(k,len(active),q.message[:13],s,iteration,len(keep),file=sys.stderr,flush=True)
            return active
        assert not keep&new
        constraints += [(z,2)for z in sorted(new)]
        keep.update(new)
    raise ValueError('cut limit')
def main(m,w):
    out={}
    for k in range(m+1):out.update(solve(m,w,k))
    v=sum(mass(m,w,x,t)for x,t in out.items())
    rate=Fraction(v,2**(w*(m+1)))
    eta=rate*(1-Fraction(1,2**(m+1)))
    print(m,w,'entries',len(out),'raw',v,'rate',rate,'eta',eta,float(eta),file=sys.stderr,flush=True)
    print(json.dumps(dict(m=m,w=w,table=sorted(out.items()),raw=v,rate=str(rate),eta=str(eta)),indent=1))
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
