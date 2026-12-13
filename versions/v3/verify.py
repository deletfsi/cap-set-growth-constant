"""Independent integer/rational replay. No NumPy and no floating-point decisions."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from collections import defaultdict
from copy import deepcopy
import json, re

ROOT = Path(__file__).resolve().parent
ROWS = (209,57,85,177,29,109,205,229,233,173,99,139,39,120,75,135,180,216,116,236,226,18,156,198,170,46,78)
BASE = Q(222967738323,10**11)
GOAL = Q(222967915909,10**11)
L = 10**26

def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)

ETA = Q(313456390457,10**12)
REFERENCE = Q(222967366751,10**11)

def check_graph(rows):
    lookup = dict(rows)
    require(len(lookup)==len(rows),'duplicate lower mask')
    require(all(0<=h<1024 and h.bit_count()<=4 and 0<=t<10 and not (h>>t)&1
                for h,t in rows),'pivot outside window or already set')
    upper = {h:h|(1<<t) for h,t in rows}
    require(len(set(upper.values()))==len(rows),'duplicate upper mask')
    # Pairwise incidence, independent of the search algorithm and its cut generation.
    adj = {h:{k for k in lookup if h!=k and k.bit_count()+1==u.bit_count()
             and k&u==k} for h,u in upper.items()}
    for h in lookup:
        for k in adj[h]:
            for i in adj[k]:
                require(h not in adj[i],'directed triangle')
    return sum(map(len,adj.values()))

def forward(m,rows):
    # Propagate integer masses from the empty prefix. The last component is
    # the first dependent row whose extra column breaks the dependence.
    state = {(0,m,-1):1}
    for j in range(10):
        nxt = defaultdict(int)
        for (mask,r,tag),a in state.items():
            free = 1<<(m-r)
            if r:
                nxt[mask|(1<<j),r-1,tag] += a*2*free*((1<<r)-1)
            if tag==-1:
                nxt[mask,r,j] += a*free
                nxt[mask,r,-1] += a*free
            else:
                nxt[mask,r,tag] += a*2*free
        state = nxt
        require(sum(state.values())==1<<((m+1)*(j+1)),'mass conservation')
    accept = dict(rows)
    return sum(a for (mask,_,tag),a in state.items() if accept.get(mask)==tag)

def check_pivot():
    data=json.loads((ROOT/'pivot.json').read_text())
    require((data['m'],data['w'])==(4,10),'pivot shape')
    pairs=[tuple(x) for x in data['table']]
    require(len(pairs)==386,'pivot size')
    text=(ROOT/'CapSetLowerBound'/'WindowDPAndMatching.lean').read_text()
    literal=text.split('def table410 :',1)[1].split(':=',1)[1].split(']',1)[0]
    require(pairs==[(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',literal)],'Lean pivot table mismatch')
    arcs=check_graph(pairs)
    x,y=forward(3,pairs),forward(4,pairs)
    require(x==367422078976 and y==data['raw']==364305053745152,'pivot masses')
    R3,R4=Q(x,1<<40),Q(y,1<<50)
    rate=R4*Q(31,32)
    require(R4==Q(data['rate']) and rate==Q(data['eta']),'pivot rates')
    require(ETA<=min(Q(10199,28672)-Q(4,1<<138),R3-Q(8,1<<134),
                     rate-Q(1,1<<63)),'pointwise rate')
    for filename,expr in [('BinGLFullRankAndS1','etaOpt1 : ℝ := 313456390457 / 1000000000000'),
                          ('WeightsAndStepMatrix','etaLo : Nat := ratDown 313456390457 1000000000000'),
                          ('WeightsAndStepMatrix','etaHi : Nat := ratUp 313456390457 1000000000000')]:
        require(expr in (ROOT/'CapSetLowerBound'/(filename+'.lean')).read_text(),'Lean eta mismatch')
    print('pivot rows',len(pairs),'arcs',arcs,'raw counts',x,y,'eta',ETA,'PASS')
    for bad,why in [([(1,1),(2,2),(4,0)],'directed triangle'),
                    ([(1,1),(2,0)],'duplicate upper mask'),([(1,0)],'pivot outside window or already set')]:
        try:
            check_graph(bad)
        except ValueError as exc:
            require(str(exc)==why,'wrong rejection')
            print('negative control rejected by',exc)
        else:
            raise RuntimeError('false positive '+why)


def ports(r,side):
    return ((r >> side) % 2, 1 - ((r >> (1-side)) % 2))

def scores(r,side):
    # Both coordinates use the >= convention here. The second one is negated in Lean.
    i,j = ports(r,0)
    bit = 1-(r//16)%2
    k = {(0,0):bit,(0,1):2,(1,0):3,(1,1):4+bit}[i,j]
    p = 4*(3*(i+j)-2)
    q = 3*(abs(i-j)-2*bit*(i+j-1))
    head = (2,2,-4,3,-3,-3)[k],(13,8,1,1,-6,-1)[k]
    return ((q,p) if side else (p-2*(i-j),q-4*(i-j))),head

def local_test():
    checked = 0
    for t in product(ROWS, repeat=3):
        checked += 1
        if any(sum((r>>k)&1 for r in t)==2 for k in range(2,8)):
            continue
        for e in (0,1):
            a,b=map(sum,zip(*(ports(r,e) for r in t)))
            require(len(set(t))==1 or a==2 or b==1, 'propagation')
            if a==b and a in (1,2):
                require(236 not in t, 'blocking row')
                require(sum(scores(r,e)[0][a-1] for r in t)<=0, 'bulk inequality')
                if not e:
                    require(sum(scores(r,e)[1][a-1] for r in t)>=1, 'head inequality')
    print('ordered triples',checked,'PASS')

def weights(c):
    z,s,v,p,q = [Q(c[k+'n'],c[k+'d']) for k in 'zsvpq']
    be,e,b=z/3,ETA,Q(320731,10**6)
    D=12+44*s
    N=48+2*D*v
    x,y=(4+4*z)/N,Q(1,16)
    u=be*e*(3*x+180*y)
    for index,(h,t) in enumerate(((s**251,Q(251,22)),(v**640,640/D),
              (p**137*q**6,137*x+6*y),(p**9*q**718/u**3,3*be*b/u+178*y))):
        require(h*(h-be*e*t)<be**2*e*b, 'failed cone inequality '+str(index))
    return N*p,128*q

def rounded(x,up):
    return -((-x.numerator)//x.denominator) if up else x.numerator//x.denominator

def trace_matrix(X,Y,which,up):
    # Work with a rational step weight normalized by 2.23^dimension.
    # Unlike the Lean polynomial products, expand a scalar walk backwards from the seam.
    def table(t):
        groups=defaultdict(Q)
        hole={0:4,27:5}.get(t)
        for r in ROWS:
            if which is not None and r==236:
                continue
            side=int(t>=14)
            a,b=ports(r,side)
            v,h=scores(r,side)
            score=0 if which is None else v[which]-int(t==0)*h[which]
            n=sum((r>>k)&1 for k in (2,3,5,6,7) if k!=hole)
            m=5-int(hole==5)-n
            scalar=1 if t==0 else 2-((r>>4)&1)
            w=X**n*(64+Y)**m*scalar*Q(100,223)**(7*(m+n)+int(t!=0))
            tag=None if hole is None else ((r>>hole)&1)^int(t==0)
            groups[a,b,score,tag]+=w
        return [(a,b,g,tag,rounded(L*w,up)) for (a,b,g,tag),w in groups.items()]
    edges={k:table(k) for k in (0,1,14,27)}
    state=defaultdict(int)
    for i,j,g,rec,w in edges[27]:
        state[j,i,g,rec]+=w
    for t in range(26,-1,-1):
        new=defaultdict(int)
        for i,j,g,tag,w in edges[0 if t==0 else 1 if t<14 else 14]:
            for (end,start,s,rec),v in state.items():
                if start!=j or (not t and (i!=end or (which is not None and g+s>=0))):
                    continue
                key=(end,i,g+s,rec) if t else (tag,rec)
                new[key]+=w*v
        state={k:(v+(L-1 if up else 0))//L for k,v in new.items()}
    return [state.get((a,b),0) for a,b in product(range(2),repeat=2)]

def step(c):
    require(all(type(i) is int and i>0 for i in c.values()), 'positive entries')
    x,y=weights(c)
    all_lo=trace_matrix(x,y,None,False)
    bad=[trace_matrix(x,y,k,True) for k in range(2)]
    mid=[v-u-w for v,u,w in zip(all_lo,*bad)]
    r=Q(2001,2000)
    left=trace_matrix(x/r**718,y*r**9,None,True)
    right=trace_matrix(x*r**6,y/r**137,None,True)
    target=Q(100*c['tn'],223*c['td'])**1000
    gaps=[]
    for k,mat in enumerate((mid,left,right)):
        require(min(mat)>0,'positive matrix')
        a,b,cc,d=mat
        # Sandwich the comparison point by consecutive grid points.
        t=rounded(target*L,k==0)
        det=(t-a)*(t-d)-b*cc
        require(t>max(a,d) and (det<0 if k==0 else det>0),'determinant '+str(k))
        gaps.append(det)
        i,j=(('v00','v01'),('vm0','vm1'),('vp0','vp1'))[k]
        v,w=c[i],c[j]
        for numer,denom in [(a*v+b*w,v),(cc*v+d*w,w)]:
            require(numer>t*denom if k==0 else numer<t*denom,'vector '+str(k))
    return gaps

def replay(certs):
    from planes import check
    check()
    check_pivot()
    local_test()
    lean=(ROOT/'Solution.lean').read_text()
    require(len(certs)==4,'four stages')
    prev=Q(2)
    for i,c in enumerate(certs,1):
        literal=lean.split('def stage'+str(i)+' : StepCert :=',1)[1].split('}',1)[0]
        require({k:int(v) for k,v in re.findall(r'(\w+) := (\d+)',literal)}==c, 'Lean certificate mismatch')
        z=Q(c['zn'],c['zd'])
        require(z==2 if i==1 else z<prev, 'strict input')
        gaps=step(c)
        prev=Q(c['tn'],c['td'])
        print('stage',i,prev,'determinants',*gaps)
    require(prev==GOAL and prev>BASE>REFERENCE,'final comparison')
    print('difference',prev-BASE,'PASS')
    for key,value in (('tn',230000000000),('sn',10**15),('v01',1)):
        alt=deepcopy(certs[-1])
        alt[key]=value
        try:
            step(alt)
        except ValueError as e:
            print('negative control',key,'rejected by',e)
        else:
            raise RuntimeError('false positive '+key)

if __name__=='__main__':
    replay(json.loads((ROOT/'certificate.json').read_text()))
