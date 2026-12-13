"""Compare the public binary subspace pairs and rational witnesses with Lean literals."""
from pathlib import Path
from fractions import Fraction
import json
import re

BASE = Path(__file__).resolve().parent
def check():
    f = json.loads((BASE / 'flag.json').read_text())
    c = json.loads((BASE / 'prices.json').read_text())
    assert f['rs'] == [1, 2, 2, 1, 1] and f['m'] == 3
    table = (BASE / 'FlagTable.lean').read_text()
    data = table.split('def outgoing : Array ℕ := #[', 1)[1].split(']', 1)[0]
    masks = [int(v) for v in data.split(',')]
    assert len(masks) == 200
    decode = (1, 3, 5, 9, 15)
    def flags(p):
        return [decode[p//unit % radix] for unit, radix in zip([1,2,10,50,100],[2,5,5,2,2])]
    edges = []
    for p, mask in enumerate(masks):
        assert 0 <= mask < 512
        small = flags(p)
        for key, block in enumerate([0,1,1,1,2,2,2,3,4]):
            if not mask >> key & 1:
                continue
            big = small.copy()
            first = [0,1,4,7,8][block]
            if small[block] == 1:
                big[block] = decode[key-first+1]
            else:
                assert small[block] != 15 and first == key
                big[block] = 15
            edges.append([small, big])
    assert sorted(edges) == sorted(f['E']) and len(edges) == 114
    assert f['mass'] == 90979456 and Fraction(15*f['mass'],16*2**28) == Fraction(c['eta'])
    text = (BASE / 'FlagOuter.lean').read_text()
    literals = text.split('def cert : StepCert :=',1)[1].split('}',1)[0]
    keys = {k:int(v) for k,v in re.findall(r'(\w+) := (\d+)', literals)}
    for k, v in zip('zsvpqt', [c['z'], *c['prices'], c['target']], strict=True):
        assert Fraction(keys[k+'n'], keys[k+'d']) == Fraction(v)
    assert c['vectors'] == [[keys['v'+k+str(i)] for i in range(2)] for k in '0mp']
    assert c['lengths'] == [253,647,143,184]
    print('114 binary flag pairs, four prices and three test vectors agree with Lean')
if __name__ == '__main__':
    check()
