"""Reproduce the bounded, heuristic search for the six-class rule. Requires NumPy.

Neither this score nor the Decimal estimate in discover.py is a proof.
The integral scores and the four rational witnesses are rechecked in Lean.
"""
from collections import defaultdict
from math import gcd, prod
from itertools import product

import numpy as np

from discover import ROWS

P = np.array([-2, -2, 1, 1, 4, 4])
Q = np.array([0, 2, 1, 1, 0, -2])
DIFF = np.array([0, 0, -1, 1, 0, 0])
Z = 2.22967366751
X = (48 + 2 * (12 + 44 * 1.0039274679) * 1.0015363471) * 1.0069644259
Y = 128 * 1.005404222
LEFT_RIGHT = np.array([.41, .41 * .895, .59 / .895, .59])


def signature(r):
    return (r & 1, 1 - (r >> 1 & 1), (r & 236).bit_count(), 1 - (r >> 4 & 1))


def weight(r, hole):
    def factor(j):
        bit = (r >> j) & 1
        return (2 - bit) / Z if j == 4 else (X if bit else 64 + Y) / Z**7

    return prod(factor(j) for j in range(2, 8) if j != hole)


def path_masses(direction):
    live = [r for r in ROWS if r != 236]
    classes = sorted(set(map(signature, live)))
    bulk = np.zeros(6)
    seam = np.zeros((6, 6, 2, 2))
    for r in live:
        bulk[classes.index(signature(r))] += weight(r, 0)
    for r, t in product(live, repeat=2):
        if (r ^ t) & 1:
            a, b = classes.index(signature(r)), classes.index(signature(t))
            seam[a, b, 1 - (r >> 4 & 1), t >> 5 & 1] += weight(r, 4) * weight(t, 5)

    # Do one DP in the three basis statistics. Later searches only take dot products.
    d = {(i, i, 0, 0, 0): 1.0 for i in range(2)}
    for step in range(1, 27):
        updates = defaultdict(float)
        side = int(step >= 14)
        use_p = side == direction
        for k, (i, j, _, _) in enumerate(classes):
            if side:
                i, j = 1 - j, 1 - i
            for (start, end, a, b, g), v in d.items():
                if i == end:
                    key = (start, j, a + (P[k] if use_p else 0),
                           b + (0 if use_p else Q[k]), g + (0 if side else i-j))
                    updates[key] += v * bulk[k]
        d = updates

    masses = [[] for _ in classes]
    for k, (_, left, _, _) in enumerate(classes):
        for e, (_, right, _, _) in enumerate(classes):
            if not seam[k, e].any():
                continue
            for (start, end, a, b, g), v in d.items():
                if start == left and end == 1 - right:
                    masses[k].append((a + (P[e] if direction else 0),
                                      b + (0 if direction else Q[e]), g,
                                      *(v * seam[k, e]).ravel()))
    return [np.array(group).T for group in masses]


def optimize(direction, limit=12):
    masses = path_masses(direction)
    best = float("inf")
    choice = None
    for p in range(1, limit + 1):
        for q in range(max(1, round(.39*p)), round(1.135*p) + 1):
            head = q * Q if direction else p * P
            for g in range(-p, p + 1):
                if gcd(p, q, g) != 1:
                    continue
                size = 6 * p + 8
                shift = 40 * max(p, q) + 40
                cost = []
                for k, (x, y, h, *entries) in enumerate(masses):
                    v = p*x + q*y + g*h
                    bins = np.clip(v.astype(int) + shift + head[k], 0, 2*shift)
                    mass = np.bincount(bins, weights=LEFT_RIGHT @ entries,
                                       minlength=2*shift+1)
                    cost.append(np.cumsum(mass)[shift-2*size-2:shift+2*size+1])
                # Monotonicity lets us substitute the smallest feasible value of
                # three thresholds. Minimize over the coupled pair separately.
                w = np.arange(-size, size+1)
                i, j = w[:, None], w[None, :]
                c0, c1, c2, _, c4, c5 = [t[size+1:3*size+2] for t in cost]
                offset = 2*size + 1
                pair = c2[:, None] + cost[3][offset + 1 - i - j]
                if direction == 0:
                    loss = (c0[:, None] + c1 + cost[4][offset + 1 - 2*np.minimum(i, j)]
                            + cost[5][offset + 1 - 2*w] + pair.min(axis=0))
                else:
                    loss = (c4[:, None] + c5 + cost[0][offset + 1 - 2*i]
                            + cost[1][offset + np.maximum(1 - i - j, 1 - 2*j)]
                            + pair.min(axis=0))
                if loss.min() >= best:
                    continue
                best = float(loss.min())
                r, t = np.unravel_index(loss.argmin(), loss.shape)
                a, b, c = w[r], w[t], w[pair[:, t].argmin()]
                if direction == 0:
                    h = [a, b, c, 1-b-c, 1-2*min(a,b), 1-2*b]
                else:
                    h = [1-2*a, max(1-a-b,1-2*b), c, 1-b-c, a, b]
                # Our search omitted the first A gauge term. Put it back on both sides.
                rule = ((head + g*DIFF).tolist(), (p*P if direction else q*Q).tolist(),
                        (np.array(h) + g*DIFF).tolist())
                choice = (p, q, g), rule
    return choice, best


if __name__ == "__main__":
    from discover import S
    for direction in (0, 1):
        (params, rule), loss = optimize(direction)
        print("direction", direction+1, "parameters", params, "loss proxy", loss)
        print("A, B, head", rule)
        if rule != S[direction]:
            raise ValueError("The search did not reproduce the published scores")
