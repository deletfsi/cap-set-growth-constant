"""Generate rational certificates. Decimal search is untrusted. See verify.py and Lean."""
from decimal import Decimal as D, getcontext
from collections import defaultdict
from pathlib import Path
import json

getcontext().prec = 55
ROWS = [209,57,85,177,29,109,205,229,233,173,99,139,39,120,75,135,180,216,116,236,226,18,156,198,170,46,78]
S = [
    ([-8,-8,6,2,16,16], [0,6,3,3,0,-6], [2,2,-4,3,-3,-3]),
    ([0,6,7,-1,0,-6], [-8,-8,4,4,16,16], [13,8,1,1,-6,-1]),
]
def cls(r):
    i,j,c = r&1,1-(r>>1&1),1-(r>>4&1)
    return ((c,2),(3,4+c))[i][j]
def matrix(X,Y,window):
    scale = D('2.23')
    def walk(k):
        states = {(a,a,i,0): D(1) for a in range(2) for i in range(2)}
        for t in range(28):
            edges = defaultdict(D)
            for r in ROWS:
                if k is not None and r==236:
                    continue
                w = D(1)
                for j in range(2,8):
                    if (t,j) in ((0,4),(27,5)):
                        continue
                    bit = (r>>j)&1
                    w *= (D(2-bit)/scale if j==4 else (X if bit else 64+Y)/scale**7)
                i,j = (r&1,1-(r>>1&1)) if t<14 else ((r>>1)&1,1-(r&1))
                s = 0 if k is None else S[k][t>=14][cls(r)] - (S[k][2][cls(r)] if t==0 else 0)
                edges[i,j,s,1-(r>>4&1) if t==0 else None,(r>>5)&1 if t==27 else None] += w
            nxt = defaultdict(D)
            for (i,j,s,o,b),w in edges.items():
                for (start,u,out,g),val in states.items():
                    if i==u and (o is None or o==out) and (b is None or start==j):
                        nxt[start,j if b is None else b,out,g+s] += val*w
            states = nxt
        a = [D(0)]*4
        for (_,b,o,g),v in states.items():
            if k is None or g<0:
                a[2*o+b] += v
        return a
    if not window:
        return walk(None)
    return [a-b-c for a,b,c in zip(walk(None),walk(0),walk(1))]

def eigen(M):
    a,b,c,d=M
    w=(a+d+((a-d)**2+4*b*c).sqrt())/2
    return w, (w-a)/b

def find(z):
    be=z/3
    e,b=D('0.313456390457'),D('0.320731')
    def H(t):
        return be*(e*t+((e*t)**2+4*e*b).sqrt())/2
    def cut(x):
        return D(int(x*10**13)-1)/10**13
    s=cut(H(D(251)/22)**(D(1)/251))
    v=cut(H(640/(12+44*s))**(D(1)/640))
    N=48+2*(12+44*s)*v
    x,y=(4+4*z)/N,D(1)/16
    u=be*e*(3*x+180*y)
    a=H(137*x+6*y).ln()
    t=(u**3*H(3*be*b/u+178*y)).ln()
    det=137*718-6*9
    p=cut(((718*a-6*t)/det).exp())
    q=cut(((137*t-9*a)/det).exp())
    X,Y=N*p,128*q
    w,h=eigen(matrix(X,Y,True))
    tilt=D(2001)/2000
    wm,hm=eigen(matrix(X/tilt**718,Y*tilt**9,False))
    wp,hp=eigen(matrix(X*tilt**6,Y/tilt**137,False))
    if not max(wm,wp)<w: raise ArithmeticError('tail test')
    return (s,v,p,q),(h,hm,hp),D('2.23')*w**D('0.001')

def generate():
    z=D(2)
    certs=[]
    for i in range(4):
        prices,vecs,r=find(z)
        n=10**11
        t=D(int(r*n)-1)/n
        print('step',i+1,'input',z,'estimate',str(r)[:18],'checkpoint',t)
        record={}
        for (u,v),a in zip([('zn','zd'),('sn','sd'),('vn','vd'),('pn','pd'),('qn','qd')],[z,*prices]):
            record[u],record[v]=a.as_integer_ratio()
        for (u,v),a in zip([('v00','v01'),('vm0','vm1'),('vp0','vp1')],vecs):
            record[u],record[v]=10**12,round(a*10**12)
        record['tn'],record['td']=int(t*n),n
        certs.append(record)
        z=t-D(1)/n
    return certs

if __name__=='__main__':
    print(json.dumps(generate(),indent=2))
