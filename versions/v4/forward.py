"""Finite, exact-rational lower certificate. All direction and digit conventions as in v1."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
import json, sys, datetime
P=Path(__file__).parent
if not __debug__:raise RuntimeError('Assertions required')
R=[209,57,85,177,29,109,205,229,233,173,99,139,39,120,75,135,180,216,116,236,226,18,156,198,170,46,78]
def pricing(c,eta):
 z=Q(c['z']);assert 2<z<Q(222967576593,10**11)
 i,j,k,l=c['lengths'];assert all(type(n)==int and n>=7 for n in (i,j,k,l))
 s,v,p,q=map(Q,c['prices']);assert min(s,v,p,q)>1
 D=12+44*s;N=48+2*D*v
 assert s**i*22 < i*eta*z/3
 assert v**j*D < j*eta*z/3
 assert p**k*N < k*eta*z/3*(4+4*z)
 assert q**l*16 < l*eta*z/3
 assert N*p==Q(c['X']) and 128*q==Q(c['Y'])
 return N*p,64+128*q
def row(r,b):
 a=r&1;c=1-((r>>1)&1)
 h=1-((r>>4)&1)
 t= ((h,2),(3,4+h))[a][c]
 i,j=(1-c,1-a) if b else (a,c)
 f1,f2=(([0,6,3,3,0,-6],[-8,-8,4,4,16,16]) if b else ([-8,-8,6,2,16,16],[0,6,7,-1,0,-6]))
 return i,j,f1[t],f2[t],[2,2,-4,3,-3,-3][t],[13,8,1,1,-6,-1][t]
def checktrips():
 for t in product(R,repeat=3):
  a,b,c=t
  if ((a&b|b&c|c&a)^(a&b&c))&252:continue
  for d in [0,1]:
   z=list(map(sum,zip(*(row(r,d)for r in t))))
   assert len(set(t))==1 or z[0]==2 or z[1]==1
   if z[0]==z[1] and z[0]in [1,2]:
    assert 236 not in t and z[z[0]+1]<=0 and (d or z[z[0]+3]>0)
 print('all 19683 row triples PASS')
def calc(X,O,joint=False):
 # Exact forward polynomial DP with one common integer denominator per seven-slot.
 from math import lcm
 unit=lcm(X.denominator,O.denominator)
 A=int(X*unit);B=int(O*unit)
 def compute(mode):
  state={(i,i,o,0,0):1 for i in (0,1)for o in (0,1)}
  for t in range(28):
   E=defaultdict(int)
   for r in R:
    if mode and r==236:continue
    i,j,a,b,h,g=row(r,t>=14)
    if not t:a-=h;b-=g
    z=(r>>5)&1
    n=(r&236).bit_count()-int(t==27)*z
    w=A**n*B**(5-int(t==27)-n)*(1 if not t else 2-(r>>4&1))
    E[i,j,a if mode&1 else 0,b if mode&2 else 0,(1-(r>>4&1)) if not t else -1,z if t==27 else -1]+=w
   nxt=defaultdict(int)
   for (i,j,a,b,o,e),w in E.items():
    for (st,prev,out,u,v),mass in state.items():
     if i==prev and (t or out==o) and (t!=27 or st==j):
      nxt[st,j if t!=27 else e,out,u+a,v+b]+=mass*w
   state=nxt
  ans=[0]*4
  for (_,e,o,u,v),val in state.items():
   if not mode or (u<0 or v<0):ans[2*o+e]+=val
  return ans
 raw=compute(0);D=unit**139
 if joint:
  loss=compute(3);return [Q(a-u,D)for a,u in zip(raw,loss)]
 return [Q(a-u-v,D)for a,u,v in zip(raw,compute(1),compute(2))]
def det(M,t):
 y=t**1000
 z=10**18
 a,b,c,d=[int(s*z/y) for s in M]
 f=(z-a)*(z-d)-b*c
 print('normalized (rounded down at 1e-18)',[a,b,c,d],'det',f,flush=True)
 return min(a,b,c,d)>0 and max(a,d)<z and f<0
def check():
 import audit_flags
 import geometry
 import flag_bridge, search_flags
 search_flags.check_saved()
 flag_bridge.check()
 print('UTC',datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
 eta=audit_flags.verify(P/'flag.json')
 c=json.loads((P/'prices.json').read_text())
 assert eta==Q(c['eta']) and eta>Q('0.313436531305')
 X,O=pricing(c,eta);checktrips()
 x,y=Q(c['X_lo']),Q(c['Y_lo'])
 assert x<=X and 64+y<=O
 X,O=x,64+y
 M=calc(X,O);f=Q(c['target'])
 print('target',f,float(f),flush=True)
 assert f==Q('2.22969266')>Q('2.22967915909') and det(M,f)
 assert not det(M,Q('2.30'))
 J=calc(X,O,True)
 assert all(a>=b for a,b in zip(J,M)) and det(J,f)
 # Recheck both tilted matrices with exact integers and no intermediate rounding.
 sys.path.insert(0,str(P.resolve().parent/'v3'))
 from direct import evaluate
 tilt=Q(2001,2000)
 for k,(xx,yy) in enumerate(((x,y),(x/tilt**718,y*tilt**9),(x*tilt**6,y/tilt**137))):
  if k:
   den,W=evaluate(xx,yy,None)
   matrix=[Q(w,den) for w in W]
   assert all(z>0 for z in matrix)
  else:
   matrix=M
  vec=c['vectors'][k]
  assert all(v>0 for v in vec)
  for i in range(2):
   value=sum(matrix[2*i+j]*vec[j]for j in range(2))
   bound=f**1000*vec[i]
   assert value<bound if k else value>bound
  print('integer vector test',k,'PASS',flush=True)
 print('PASS finite certificate',datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
if __name__=='__main__':check()
