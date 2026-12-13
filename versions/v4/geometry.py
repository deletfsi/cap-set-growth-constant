"""Finite geometry and disjoint-line packing checks. No packages required."""
from itertools import combinations, chain
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
if not __debug__:raise RuntimeError("run without -O")
data=json.loads(Path(__file__).with_name('geo.json').read_text())
T,U,M=(set(data[k])for k in ['T','U','M'])
F=set(range(2187))
assert len(T)==160 and len(U)==200 and len(M)==182 and T<M<=F
def third(a,b):
 c=0
 for k in (1,3,9,27,81,243,729):c+=k*((-(a//k)-(b//k))%3)
 return c
def lines(X):return [(a,b,third(a,b))for a,b in combinations(sorted(X),2)if third(a,b)>b and third(a,b)in X]
def active(X):return set(chain.from_iterable(lines(X)))
def colour(X,key,sizes):
 parts=list(map(set,data[key])); assert list(map(len,parts))==sizes
 assert set.union(*parts)==X and sum(sizes)==len(X)
 phi={x:i for i,A in enumerate(parts)for x in A}
 assert all(sum(phi[a] for a in e)%3==0 for e in lines(X))
 return parts
assert not lines(T) and F-{third(x,y)for x in T for y in T}==U
assert not U&{third(x,y) for x in M for y in M}
W=F-{third(x,y) for x in T for y in U}
assert len(W)==229 and M<W and not U&{third(x,y) for x in W for y in W}
assert len(lines(W))==2050
assert len(lines(U))==80 and len(active(U))==136
u=colour(active(U),'ordinary',[8,64,64]); assert all(not lines(c) for c in u)
assert len(lines(M))==336
z,p,n=colour(M,'root',[16,83,83])
C=active(z);assert len(C)==12 and len(lines(C))==8
f=lambda a: (a//3+a//729)%3
assert sorted(Counter(map(f,C)).values())==[4,4,4]
assert all(len(set(map(f,l)))==3 for l in lines(C))
for A,key in ((p,'pos'),(n,'neg')):
 assert len(lines(A))==35 and len(active(A))==59
 # The 24 isolated points are ignored at this split.
 data[key]=[list(active(A)&set(u))for u in data[key]]
 for B in colour(active(A),key,[1,29,29])[1:]:
  e=lines(B)
  assert len(e)==11 and len(active(B))==23 and len(set.intersection(*map(set,e)))==1
for X,k,L in zip((U,M),(8,22),json.loads(Path(__file__).with_name('packing.json').read_text())):
 assert len(L)==k and len(set(chain(*L)))==3*k and all(tuple(e)in lines(X) for e in L)
 print('disjoint lines',len(X),k)
print('PASS geometry |T|,|U|,|M|,|W|',len(T),len(U),len(M),len(W))
