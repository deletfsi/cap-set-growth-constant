"""Build the 14 affine planes, enumerate their binary subspaces, and check the price."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from re import search

def require(ok, name):
    if not ok:
        raise ValueError(name)

def check():
    # Blocks of the Steiner quadruple system on eight points.
    planes = {frozenset(i for i in range(8) if (i & a).bit_count() % 2 == bit)
              for a in range(1, 8) for bit in (0, 1)}
    require(len(planes) == 14 and all(len(p) == 4 for p in planes), 'planes')
    require(all(len(u & v) <= 2 for u, v in combinations(planes, 2)), 'separation')
    require(all(frozenset(7-i for i in range(8) if i not in p) in planes
                for p in planes), 'dual')
    for k in (3, 5):
        for r in combinations(range(8), k):
            hit = [p for p in planes if p <= set(r) or set(r) <= p]
            require(len(hit) == 1, 'reader')
    src = Path(__file__).parent/'CapSetLowerBound'/'Tetrads.lean'
    text = src.read_text().split('def planeMask',1)[1]
    masks = list(map(int,search(r'\[([0-9,]+)\]',text)[1].split(',')))
    require(len(masks)==14 and set(masks)=={sum(2**i for i in p) for p in planes}, 'source')
    # Each reduced basis is encoded by its four 8-bit vectors. The earliest
    # 1 is its pivot. All entries in other pivot positions are zero.
    n_all = n_kept = 0
    for v in combinations(range(8),4):
        fields = [(i,j) for i,p in enumerate(v) for j in range(p+1,8) if j not in v]
        bases = set()
        for bits in product((0,1),repeat=len(fields)):
            basis = [1<<p for p in v]
            for bit,(i,j) in zip(bits,fields):
                basis[i] |= bit<<j
            bases.add(tuple(basis))
        n_all += len(bases)
        if frozenset(v) in planes:
            n_kept += len(bases)
    require((n_all,n_kept)==(200787,72785),'Grassmannian count')
    # The denominator is the open cell count, NOT all Gr(4,8).
    base = prod(1-F(1,2**i) for i in range(1,21)) * (1-F(1,2**20))
    price = base*F(n_kept,65536)*(1-F(1,10**8))
    require(base>F(28878809,10**8) and price>F(320731,10**6),'price')
    bad = lambda b:2*(1+b+b*b+b**3)*10**8
    require(bad(60)<2**60, 'base case')
    # 2B(n)-B(n+1), apart from the constant multiplier, is
    # n^3 - 2n^2 - 4n - 2, positive for n >= 60.
    require(2*bad(60)-bad(61)==2*10**8*(60**3-2*60**2-4*60-2),'tail')
    print('affine planes',len(planes),'subspaces',n_all,'selected',n_kept,'PASS')

if __name__ == '__main__':
    check()
