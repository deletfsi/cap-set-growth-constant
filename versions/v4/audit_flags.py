"""Independent check via actual binary column cosets, no SAT or profile obstructions."""
import sys, json, itertools
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
@lru_cache(None)
def cosets(H,n):
 seen=set(H);out=[]
 for i in range(1,n):
  if i in seen:continue
  out.append(i)
  seen.update(j^i for j in H)
 return tuple(out)
def plus(h,i):return tuple(sorted(h+tuple(v^i for v in h)))
@lru_cache(None)
def profile(H,rs):
 g=0;P=[]
 for w in rs:
  P.append(sum(1<<a for a in {(i>>g)%(1<<w) for i in H if i%(1<<g)==0}))
  g+=w
 return tuple(P)
def test(m,rs,E):
 w=sum(rs);N=1<<w
 p=lambda h:profile(h,rs)
 found=set();mass=0;counts=[0,0,0,0]
 subs={(0,)}
 for d in range(m+1):
  new=set()
  for A in subs:
   counts[0]+=1
   v=cosets(A,N)
   H={x:plus(A,x)for x in v}
   if d<m:new.update(H.values())
   pa=p(A)
   # x^y is the third direction when all three lower images coincide.
   allowed=set()
   for x,K in H.items():
    e=pa,p(K)
    if e in E:
     found.add(e)
     allowed.update(i^x for i in A)
     total=(1<<d)
     for i in range(d):total*=(1<<m)-(1<<i)
     mass+=total
   for x in allowed:
    for y in allowed:
     if x^y in allowed:raise ValueError(('same lower',A,x,y,x^y))
    counts[1]+=len(allowed)
   if d==m:continue
   # Cyclic three-column test over the entire quotient after prefix elimination.
   neigh={x:0 for x in v};back={x:0 for x in v}
   for x,y in itertools.combinations(v,2):
    Q=p(plus(H[x],y))
    if (p(H[x]),Q) in E:neigh[x]|=1<<y;back[y]|=1<<x
    if (p(H[y]),Q) in E:neigh[y]|=1<<x;back[x]|=1<<y
   counts[2]+=len(v)*(len(v)-1)
   for x in v:
    r=neigh[x];two=0
    while r:
     y=(r&-r).bit_length()-1;r&=r-1
     two|=neigh[y];counts[3]+=1
    if two&back[x]:raise ValueError(('directed triangle',A,x))
  subs=new
 if E!=found:raise ValueError('unrealized flags')
 return mass, F(mass*((1<<(m+1))-1),1<<((m+1)*(w+1))),counts
def verify(path):
 obj=json.loads(Path(path).read_text());m=obj['m'];rs=tuple(obj['rs']);E={tuple(map(tuple,e))for e in obj['E']}
 if len(E)!=len(obj['E']):raise ValueError('repeated')
 q,f,c=test(m,rs,E)
 if obj['mass']!=q:raise ValueError('mass')
 print(Path(path).name,m,rs,len(E),q,str(f),float(f),c,flush=True)
 return f
if __name__=='__main__':
 for p in sys.argv[1:]:verify(p)
