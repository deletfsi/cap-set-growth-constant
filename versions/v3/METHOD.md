# A four-of-eight rule for all-nonzero words

For a ternary cap set in dimension $n$ let $r_3(n)$ be the maximum size. The [Lean proof](Solution.lean) establishes

$$
\lim_{n\to\infty}r_3(n)^{1/n}\ \ge\ 222967915909/10^{11}=2.22967915909.
$$

The change concerns the all-nonzero part of the mixed node in the grouped filling construction. We retain the one-zero matching from [v2](../v2/METHOD.md), the two score tests from [v1](../v1/METHOD.md), and the same convergence theorem. The boundary rule below is a small instance of the idea of pricing multiple profiles with compatible readers in [Lu, Appendix C](https://arxiv.org/abs/2611.30110). Here a distance-four code removes all ambiguity before looking at the free entries of a basis.

## Affine planes as pivot profiles

Let $V$ be a uniform invertible binary $b$-by-$b$ matrix. For an all-nonzero word, let $X$ be its positive-coordinate set and put $k=|X|$. In the span of the columns of $V$ indexed by $X$, the pivot rows are exactly the possible earliest nonzero positions of vectors. Work with zero-based indices. When $4\le k\le b-4$, take every row before $k-4$ as a pivot, no row at or after $k+4$, and choose four of the eight intervening positions. Label those positions $0,\ldots,7$ by their three binary digits. The four selected positions must form an affine plane in $\mathbb F_2^3$. Equivalently, they satisfy a common nontrivial affine equation $a\cdot x=c$ for one of the seven nonzero normals and one of the two binary constants.

This gives the fourteen weight-four words of the extended binary Hamming code of length eight. In particular the original prefix is present. Any two distinct planes meet in at most two points. Deleting one position from a permitted pivot set or adding one position to it therefore determines the original set uniquely, even when the changed position lies outside the window. Reversal followed by complementation preserves this family since reversal of the eight labels is translation by the all-ones vector. [Tetrads.lean](CapSetLowerBound/Tetrads.lean) checks separation and dual closure on the masks and proves the lifted reader properties.

## Why mixed triples still separate

When two accepted one-zero edges have the same lower space, their upper pivot sets agree by determinism of the matching. The common pivot set is one position short of the all-nonzero profile. We recover this profile and use its missing row to read the two upper canonical vectors. Agreement there would make them identical on the whole ambient pivot set, hence equal. Their intersection is the common lower space, whose pivots exclude their distinguished pivot. This is impossible. For a common upper space, upper injectivity of the matching gives a common lower pivot set with one extra row. Recovering this row gives the corresponding argument for the lower reader.

The [mixed-line proof](CapSetLowerBound/NodeColorAndMixed.lean) uses these two reader identities. For the opposite orientation the column complement in the reversed inverse transpose has precisely the reversed complementary pivot set. Indeed the two spaces are orthogonal before reversal. A pair of vectors with equal leading and trailing position would have dot product one. Complementary dimensions then force the claimed identity. [PivotShift.lean](CapSetLowerBound/PivotShift.lean) includes this proof. The [recovery theorem](CapSetLowerBound/NodeRecoveryAndAllNZ.lean) handles the cases with zero, one, two or three all-nonzero words.

## Integer count

Let $C(P)$ count invertible matrices giving pivot set $P$ for fixed $X$. Suppose $i$ is a pivot and $j=i+1$ is absent. Choose a vector starting in row $i$, and let $t$ be its bit at $j$. Replace the two matrix rows by $(R_j-tR_i,R_i)$. The chosen vector now starts at $j$. All other old pivots survive, and the row transformation is invertible given $t$. Consequently
$$
C(P)\le 2C((P\setminus\{i\})\cup\{j\}).
$$
The injection is proved for arbitrary dimension in [PivotShift.lean](CapSetLowerBound/PivotShift.lean). An explicit path of adjacent moves from the prefix reaches each plane. A plane with local pivot positions $q_0<\cdots<q_3$ needs $d=\sum_i(q_i-i)$ moves.

| Moves | Planes | Contribution in units of $2^{-16}$ |
| ---: | ---: | ---: |
| 0 | 1 | 65536 |
| 4 | 1 | 4096 |
| 6 | 1 | 1024 |
| 8 | 8 | 2048 |
| 10 | 1 | 64 |
| 12 | 1 | 16 |
| 16 | 1 | 1 |
| **Total** | **14** | **72785** |

[TetradCount.lean](CapSetLowerBound/TetradCount.lean) verifies all paths and combines the disjoint counts. The prefix probability is at least $28878809/10^8$ by the inherited Schur computation. Multiplying by $72785/65536$ gives at least $32073121/10^8$ on each of these layers. For $b\ge144$ the omitted layers contain at most $2(1+b+b^2+b^3)\le 2^b/10^8$ supports. The resulting unconditional all-nonzero price is at least $320731/10^6$. The one-zero price stays at $313456390457/10^{12}$.

[planes.py](planes.py) independently generates the planes from the affine equations, verifies all three- and five-position readers, and enumerates the 200787 reduced four-dimensional subspaces of the eight-dimensional binary space. The 72785 selected subspaces are compared to the 65536 in the prefix cell. This is a ratio to a single cell. The Lean argument for arbitrary $b$ uses the injection above.

## Bootstrap and replication

Run the commands in the [repository README](../../README.md). The algorithm for assembling the four certificates is [discover.py](discover.py). The four pairs of input and output values are as follows.

| Round | Strict input | Lower bound |
| ---: | ---: | ---: |
| 1 | 2 | 2.22933754980 |
| 2 | 2.22933754979 | 2.22967867497 |
| 3 | 2.22967867496 | 2.22967915841 |
| 4 | 2.22967915840 | 2.22967915909 |

For input $z$, put $\beta=z/3$, $e=313456390457/10^{12}$, $B=320731/10^6$. The node price is the positive root of $h^2=\beta e t h+\beta^2eB$. We use rational witnesses below this root at the four inherited cone tests. The upper and lower fixed-point enclosures of $B$ are both updated. [Solution.lean](Solution.lean) checks all eight loss matrices by kernel reduction and applies the bootstrap theorem four times. [Growth.lean](Growth.lean) identifies the supremum with the ordinary limit.

[verify.py](verify.py) compares the rational inputs to their Lean literals, recomputes prices, walks backward on a directed rounding grid, and checks Perron vectors and determinants. It rejects malformed data including a falsely increased final target. [direct.py](direct.py) instead evaluates walks forward with unbounded integers. Every walk uses exactly 139 seven-dimensional slots and 27 scalars, so a common denominator clears the comparison with the thousandth power of the proposed rate. This second calculation uses no rounding. Both were written within this project and share the same mathematical model. The [UTC replay](verification.txt) records internal clock readings, hashes, return codes and axiom reports.
