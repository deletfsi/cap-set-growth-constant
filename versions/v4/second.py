"""Reverse matrix expansion, fixed-precision rational intervals, separate C++ flag audit."""
import subprocess, tempfile, json, datetime, copy, sys, math, os
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'v3'))
import verify as b
if not __debug__: raise RuntimeError('Do not disable assertions')
root=Path(__file__).resolve().parent
def now():print('UTC',datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
def comp(a):
 assert len(a)==5
 return sum((1<<(4*(4-i)))*t for i,t in enumerate(a))
def direct(f):
 assert f['rs']==[1,2,2,1,1] and f['m']==3
 pairs=''.join(f'{comp(x)} {comp(y)}\n' for x,y in f['E'])
 with tempfile.TemporaryDirectory() as d:
  cc=str(Path(d)/'direct')
  subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',str(root/'Direct.cpp'),'-o',cc],check=True)
  s=subprocess.run([cc],input=pairs,text=True,stdout=subprocess.PIPE,check=True).stdout
 print(s,end='')
 m,t=map(int,s.splitlines()[-1].split())
 assert t==2**28 and m==f['mass']
 return F(m,t)*F(15,16)
def verify(c,eta):
 z=F(c['z']);assert z==F(222967576592,10**11)<b.GOAL
 assert F(c['eta'])==eta
 s,v,p,q=map(F,c['prices'])
 D=44*s+12; N=2*D*v+48
 alpha=(F(1,22),1/D,(4+4*z)/N,F(1,16))
 for n,w,a in zip(c['lengths'],(s,v,p,q),alpha,strict=True):
  assert n>=7 and w>1
  rhs=n*a*z*eta/3
  assert w.numerator**n*rhs.denominator<rhs.numerator*w.denominator**n, 'block price'
 assert F(c['Y'])==q*128 and F(c['X'])==p*N
 X=F(16164833856,10**8);Y=F(12869689941,10**8)
 assert X==F(c["X_lo"])<=p*N and Y==F(c["Y_lo"])<=q*128
 mat=[x-y-z for x,y,z in zip(b.trace_matrix(X,Y,None,False),b.trace_matrix(X,Y,0,True),b.trace_matrix(X,Y,1,True))]
 assert min(mat)>0
 t=F(c['target']); assert t>b.GOAL
 v,w=10**12,895629974197
 left=mat[0]*v+mat[1]*w;right=mat[2]*v+mat[3]*w
 upper=b.rounded((100*t/223)**1000*b.L,True)
 print('scaled lower matrix',mat,'power upper',upper)
 print('row margins',left-upper*v,right-upper*w)
 assert min(left-upper*v,right-upper*w)>0, 'spectral check'
 tilt=F(2001,2000)
 for k,(xx,yy) in enumerate(((X/tilt**718,Y*tilt**9),(X*tilt**6,Y/tilt**137)),1):
  A,B,C,D=b.trace_matrix(xx,yy,None,True)
  a,r=c['vectors'][k]
  threshold=b.rounded((100*t/223)**1000*b.L,False)
  assert min(A,B,C,D,a,r)>0 and (threshold-A)*(threshold-D)>B*C
  assert A*a+B*r<threshold*a and C*a+D*r<threshold*r
  print('directed rounding tail',k,'PASS')
def main():
 now()
 f=json.loads((root/'flag.json').read_text());c=json.loads((root/'prices.json').read_text())
 assert F(c['target'])==F(222969266,10**8)
 eta=direct(f);b.local_test()
 verify(c,eta)
 for k in ['eta','prices','target','lengths','X']:
  alt=copy.deepcopy(c)
  if k=='eta':alt[k]='0.318'
  if k=='prices':alt[k][2]='1.008'
  if k=='target':alt[k]='2.30'
  if k=='lengths':alt[k][3]=1
  if k=='X':alt[k]='162'
  try:verify(alt,eta)
  except AssertionError as ex:print('rejected',k,str(ex))
  else:raise RuntimeError(k)
 print('second checker passed');now()
if __name__=='__main__':main()
