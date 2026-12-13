"""Exact forward check of the growth witnesses without interval rounding."""
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
import json

F = Fraction
ROWS = (18,29,39,46,57,75,78,85,99,109,116,120,135,139,156,170,173,177,180,198,205,209,216,226,229,233,236)
THRESHOLDS = ((2,2,-4,3,-3,-3),(13,8,1,1,-6,-1))

def check(p, msg):
    if not p:
        raise ArithmeticError(msg)

def terms(row, t):
    i, j, h = row % 2, 1-row//2%2, 1-row//16%2
    a, b = 3*(i+j)-2, abs(i-j)-2*h*(i+j-1)
    if t<14:
        delta = 4*a-2*(i-j), 3*b-4*(i-j)
    else:
        delta = 3*b, 4*a
    if t==0:
        klass = [[h,2],[3,4+h]][i][j]
        delta = tuple(u-v[klass] for u,v in zip(delta,THRESHOLDS))
    return (i,j,delta) if t<14 else (1-j,1-i,delta)

def evaluate(X,Y,k):
    # Every closed walk has 139 seven-dimensional slots and 27 scalar slots.
    den = lcm(X.denominator,Y.denominator)
    x, u = int(X*den), int((Y+64)*den)
    bulk = [[x**j*u**(n-j) for j in range(n+1)] for n in (4,5)]
    ans = [0,0,0,0]
    path = {(i,i,0,0):1 for i in range(2)}
    for t in range(28):
        nxt = defaultdict(int)
        edges = [defaultdict(int),defaultdict(int)]
        for r in ROWS:
            if r==236 and k is not None:
                continue
            i,j,sc = terms(r,t)
            tbit = (2*(1-r//16%2) if not t else r//32%2 if t==27 else 0)
            n = (r & (204 if t==27 else 236)).bit_count()
            w = bulk[int(t!=27)][n] * (1 if t==0 else 2-r//16%2)
            edges[i][j,0 if k is None else sc[k],tbit] += w
        for (start,i,s,c),v in path.items():
            for (j,d,h),w in edges[i].items():
                if t<27:
                    nxt[start,j,s+d,c+h] += w*v
                elif j==start and (k is None or s+d<0):
                    ans[c+h] += w*v
        path = nxt
    return den**139,ans

def run(c):
    z,s,v,p,q,t=[F(c[k+'n'],c[k+'d']) for k in 'zsvpqt']
    a,b = z*F(313456390457,3*10**12), z*F(320731,3*10**6)
    d = 12+44*s
    mass = 48+2*d*v
    x = (4+4*z)/mass
    aux = a*(3*x+F(180,16))
    for left,right in [(s**251,F(251,22)),(v**640,640/d),(p**137*q**6,137*x+F(6,16)),
                       (p**9*q**718/aux**3,3*b/aux+F(178,16))]:
        check(left**2<a*(right*left+b),'quadratic test')
    X,Y = mass*p,128*q
    den,A = evaluate(X,Y,None)
    for k in (0,1):
        dd,B = evaluate(X,Y,k)
        check(dd==den,'denominator')
        A = [u-v for u,v in zip(A,B)]
    def witness(D,W,tag):
        l,r=c['v'+tag+'0'],c['v'+tag+'1']
        check(min(W)>0 and min(l,r)>0,'positivity')
        for i,vi in enumerate((l,r)):
            gap = (l*W[2*i]+r*W[2*i+1])*t.denominator**1000-vi*D*t.numerator**1000
            check(gap>0 if tag=='0' else gap<0,'Perron comparison')
    witness(den,A,'0')
    tilt = F(2001,2000)
    witness(*evaluate(X/tilt**718,Y*tilt**9,None),'m')
    witness(*evaluate(X*tilt**6,Y/tilt**137,None),'p')
    return z,t

if __name__=='__main__':
    data = json.loads(Path(__file__).with_name('certificate.json').read_text())
    prev = F(2)
    for n,s in enumerate(data):
        z,t = run(s)
        check((z==prev if n==0 else z<prev) and t>prev,'bootstrap')
        print('step',n+1,'input',z,'target',t,'PASS',flush=True)
        prev = t
    check(prev==F(222967915909,10**11)>F(222967897,10**8)>F(222967738323,10**11),'target')
    print('integer check PASS')
