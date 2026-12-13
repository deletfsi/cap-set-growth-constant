"""Flag incidences on an ordered sequence of binary vector spaces."""
import itertools, functools, sys, time, datetime, json
from fractions import Fraction as F
from collections import defaultdict, Counter
from pathlib import Path
cache=functools.lru_cache(None)
@cache
def elements(h):return tuple(i for i in range(h.bit_length()) if h>>i&1)
@cache
def add(h,v):return h|sum(1<<(i^v) for i in elements(h))
@cache
def extend(h,r):
 v={}
 for i in range(1,1<<r):
  if h>>i&1==0:v.setdefault(add(h,i),i)
 return tuple(v.items())
@cache
def rank(h):return h.bit_count().bit_length()-1
@cache
def spaces(r):
 S={1}
 for _ in range(r):S|={u for h in S for u,_ in extend(h,r)}
 return sorted(S)
@cache
def dims(P):return tuple(map(rank,P))
@cache
def inc(P,rs):
 return [(P[:i]+(u,)+P[i+1:],(i,v)) for i,r in enumerate(rs) for u,v in extend(P[i],r)]
def move(P,label):
 j,v=label;return P[:j]+(add(P[j],v),)+P[j+1:]
def weight(m,rs):
 w=sum(rs);D=defaultdict(int);idx=[]
 for i,r in enumerate(rs):idx.extend([i]*r)
 for mask in range(1<<w):
  if mask.bit_count()>m:continue
  count=1;k=0
  for j in range(w):
   if mask>>j&1:count*=(1<<m)-(1<<k);k+=1
   else:count*=1<<k
  pa=[0]*len(rs)
  for j in range(w):pa[idx[j]]+=mask>>j&1
  u=0
  for j in range(w):
   if not(mask>>j&1):
    u+=1;D[tuple(pa),idx[j]]+=count*(1<<(w-u))
 blocks=defaultdict(list)
 profiles=list(itertools.product(*(spaces(r)for r in rs)))
 for P in profiles:
  if sum(dims(P))>m:continue
  for Q,(i,v) in inc(P,rs):blocks[dims(P),i].append((P,Q))
 out={}
 for key,es in blocks.items():
  v=D[key];assert v%len(es)==0
  for e in es:out[e]=v//len(es)
 assert sum(out.values())==sum(D.values())
 return profiles,out
def constraints(profiles,rs,m,weight):
 E={e:k for k,e in enumerate(weight)}
 forbidden=set()
 def bad(*es):
  if all(e in E for e in es):forbidden.add(tuple(sorted(set(E[e] for e in es))))
 # For coincident lower images three differences add to zero.
 for P in profiles:
  if sum(dims(P))>m:continue
  ahead=inc(P,rs)
  for (U,x),(V,y) in itertools.combinations(ahead,2):
   if x[0]!=y[0]:bad((P,U),(P,V))
   else:bad((P,U),(P,V),(P,move(P,(x[0],x[1]^y[1]))))
  if sum(dims(P))>=m:continue
  # Three distinct leading quotient vectors.
  for (X,x),(Y,y),(Z,z) in itertools.combinations(ahead,3):
   XY=move(X,y);XZ=move(X,z);YZ=move(Y,z)
   bad((X,XY),(Y,YZ),(Z,XZ))
   bad((X,XZ),(Y,XY),(Z,YZ))
  # Two equal leading quotient vectors. Their difference starts later.
  for (X,x),(Y,y) in itertools.permutations(ahead,2):
   XY=move(X,y)
   if x[0]<y[0]:bad((X,XY),(Y,XY))
   elif x[0]==y[0]:
    for U,(j,v) in inc(X,rs):
     if j>x[0]:bad((X,XY),(Y,XY),(X,U))
 return sorted(forbidden)
def run(m,pat,t,seed=17):
 from ortools.sat.python import cp_model as cp
 rs=tuple(map(int,pat));w=sum(rs);pref=f'candidate_{m}_{pat}'
 profiles,wt=weight(m,rs);bad=constraints(profiles,rs,m,wt)
 print(datetime.datetime.now(datetime.timezone.utc),'m',m,'pat',pat,'flags',len(wt),'forbidden',Counter(map(len,bad)),flush=True)
 model=cp.CpModel();x=[model.new_bool_var('') for _ in wt]
 for e in bad:model.add_bool_or([~x[j]for j in e])
 model.maximize(sum(x[j]*v for j,v in enumerate(wt.values())))
 den=1<<(w*(m+1)); factor=F(2**(m+1)-1,2**(m+1))
 class C(cp.CpSolverSolutionCallback):
  def on_solution_callback(self):
   a=[e for v,e in zip(x,wt) if self.value(v)]
   z=sum(wt[e]for e in a)
   print(round(self.wall_time,3),z,float(factor*z/den),len(a),flush=True)
   Path(pref+'.json').write_text(json.dumps({'m':m,'rs':rs,'E':a,'mass':z},separators=(',',':')))
 s=cp.CpSolver()
 s.parameters.num_search_workers=1;s.parameters.random_seed=seed;s.parameters.max_time_in_seconds=t
 status=s.solve(model,C())
 print(s.status_name(status),float(factor*int(round(s.objective_value))/den),float(factor*s.best_objective_bound/den),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],float(sys.argv[3]))

def check_saved():
 f=json.loads(Path(__file__).with_name('flag.json').read_text())
 m,rs=f['m'],tuple(f['rs'])
 profiles,wt=weight(m,rs)
 bad=constraints(profiles,rs,m,wt)
 chosen={tuple(map(tuple,e))for e in f['E']}
 ids={i for i,e in enumerate(wt)if e in chosen}
 assert len(ids)==len(chosen)==len(f['E'])
 assert not any(set(es)<=ids for es in bad)
 assert sum(wt[e]for e in chosen)==f['mass']
 print('Search model',len(wt),'variables',len(bad),'forbidden subsets. Saved mass',f['mass'])
