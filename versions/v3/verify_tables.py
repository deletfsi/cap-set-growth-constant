"""Additional exact checks on the original six-position rule and the new pivot index."""
import json
import re
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
from itertools import product

HERE = Path(__file__).resolve().parent

def require(value, message):
    if not value:
        raise ValueError(message)

@lru_cache(None)
def append_row(space, row):
    # A span of binary row vectors is represented by its complete set of elements.
    return space | frozenset(x ^ row for x in space)

def exhaustive(table):
    # Enumerate all 6-by-3 binary matrices directly, with two data columns
    # and one extra column. Compare the ranks of each of the six prefixes.
    count = 0
    for rows in product(range(8), repeat=6):
        full = data = frozenset([0])
        tag = None
        mask = 0
        for j, row in enumerate(rows):
            full = append_row(full,row)
            if row % 4 not in data:
                mask |= 1 << j
                data = append_row(data,row % 4)
            if tag is None and len(full)>len(data):
                tag = j
        if tag is not None and table.get(mask)==tag:
            count += 1
    return count

def check():
    src = (HERE/'CapSetLowerBound'/'WindowDPAndMatching.lean').read_text()
    block = src.split('def table26 :',1)[1].split(':=',1)[1].split(']',1)[0]
    pairs = [(int(a),int(b)) for a,b in re.findall(r'\((\d+), (\d+)\)',block)]
    old = dict(pairs)
    require(len(pairs)==len(old),'rank-two lookup keys')
    require(all(0<=x<64 and x.bit_count()<=2 and 0<=t<6 and x & (1<<t)==0
                for x,t in pairs),'invalid six-position entry')
    require(len({x|(1<<t) for x,t in pairs})==len(old),'rank-two upper masks')
    cnt = exhaustive(old)
    require(cnt==93248 and Fraction(cnt,8**6)==Fraction(10199,28672),'rank-two mass')
    print('six positions:',cnt,'of',8**6,'binary matrices accepted')
    pivot = json.loads((HERE/'pivot.json').read_text())
    w = pivot['w']
    code = int(re.search(r'let d := \((\d+) / 16 \^ H\)',src).group(1))
    decode = {i:((code>>(4*i))&15)-1 for i in range(1<<w) if ((code>>(4*i))&15)}
    require(code >> (4<<w)==0 and sorted(decode.items())==[tuple(p) for p in pivot['table']],
            'packed index')
    print('all',1<<w,'keys in the packed index agree with the list')
    print('PASS')

if __name__=='__main__':
    check()
