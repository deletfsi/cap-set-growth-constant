// Independent check, specifically for 1|2|2|1|1 and three residual columns.
// Read pairs of base-16 flags. A row-reduced basis keeps one vector per pivot bit.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <algorithm>
using Bits = __uint128_t;
namespace {
struct Basis {
  int col[7]{};
  int reduce(int v) const {
    for (int i=0;i<7;++i) if (v&(1<<i)) v^=col[i];
    return v;
  }
  Basis with(int v) const {
    Basis c=*this;
    v=reduce(v);
    if (v) {
      int p=__builtin_ctz(v);
      for (int i=0;i<p;++i) if (c.col[i]&(1<<p)) c.col[i]^=v;
      c.col[p]=v;
    }
    return c;
  }
  uint64_t id() const {
    uint64_t out=0;
    for (int i:col) out=(out<<7)+i;
    return out;
  }
  int code() const {
    int ans=0, k=0;
    for (int s:{1,2,2,1,1}) {
      int m=1;
      for (int i=k;i<k+s;++i) {
        int x=(col[i]>>k)&((1<<s)-1);
        for (int j=0;j<(1<<s);++j) if (m&(1<<j)) m|=1<<(x^j);
      }
      ans=16*ans+m;
      k+=s;
    }
    return ans;
  }
};
std::set<std::pair<int,int>> rules,seen;
std::map<uint64_t,Bits> extensions;
bool accept(int a,int b) {
  if (rules.count({a,b})==0) return false;
  seen.insert({a,b}); return true;
}
long long triples=0;
void test(Basis H,int d) {
  int code=H.code();
  std::array<Basis,128> ext{};
  std::array<Bits,128> neighbors{};
  std::vector<int> allowed, reps;
  Bits ok=0;
  for (int v=0;v<128;++v) {
    ext[v]=H.with(v);
    if (v!=0 && v==H.reduce(v)) reps.push_back(v);
    if (accept(code,ext[v].code())) {
      assert(v!=0 && H.reduce(v)!=0);
      ok|=Bits(1)<<v;
      allowed.push_back(v);
    }
  }
  extensions[H.id()]=ok;
  for (int a:allowed) for (int b:allowed) assert(!((ok>>(a^b))&1));
  if (d==3) return;
  for (int a:reps) for (int b:reps)
    if (a!=b && accept(ext[a].code(),ext[a].with(b).code())) neighbors[a]|=Bits(1)<<b;
  for (int a:reps) for (int b:reps) for (int c:reps) {
    ++triples;
    assert(!((neighbors[a]>>b)&(neighbors[b]>>c)&(neighbors[c]>>a)&1));
  }
}
}
int main(){
  int l,u;
  while (std::cin>>l>>u) {bool fresh=rules.insert({l,u}).second; assert(fresh);}
  std::map<uint64_t,Basis> cur{{0,Basis{}}};
  for (int d=0;d<=3;++d) {
    std::map<uint64_t,Basis> next;
    for (auto const& item:cur) {
      Basis h=item.second; test(h,d);
      if (d<3) for (int a=1;a<128;++a)
        if (a==h.reduce(a)) {auto z=h.with(a); next[z.id()]=z;}
    }
    std::cout<<"rank "<<d<<" count "<<cur.size()<<"\n";
    cur.swap(next);
  }
  assert(seen==rules);
  uint64_t mass=0,total=0;
  for(int i=0;i<128;++i) for(int j=0;j<128;++j) {
    Basis two=Basis{}.with(i).with(j);
    for(int k=0;k<128;++k) {
      Bits mask=extensions.at(two.with(k).id());
      for (int v=0;v<128;++v) {mass+=(mask>>v)&1; ++total;}
    }
  }
  std::cout<<"triples "<<triples<<"\n"<<mass<<" "<<total<<"\n";
}
