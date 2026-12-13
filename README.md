# Cap set growth constant

**v3 · Lean 4.36.0 · $\Lambda \ge 2.22967915909$**

Let $r_3(n)$ be the largest size of a subset of $\mathbb F_3^n$ in which $a+b+c=0$ implies $a=b=c$. The [v3 theorem](versions/v3/Solution.lean) proves

$$
\Lambda=\lim_{n\to\infty}r_3(n)^{1/n}
=\sup_{n\ge1}r_3(n)^{1/n}
\ \ge\ \frac{222967915909}{10^{11}}
\ >\ \frac{222967738323}{10^{11}}.
$$

The gain over [v2](versions/v2/) is exactly $177586/10^{11}=0.00000177586$. The gain over the [pinned reference theorem](https://github.com/math-optimization-problems/c4a-cap-set-constant/blob/97f60ca091d9f6f9d5df9c82771bfe30b957b50b/lower-bound-lean/CapSetLowerBound/BootstrapCertsAndMain.lean#L583-L585) is $0.00000549158$. These comparisons concern the specified sources. No claim of optimality or global priority is made.

### What changed in v3

We use the 14 affine planes of the binary cube to choose four pivot rows among eight. Any three positions in one plane determine the fourth. This gives unambiguous readers for the mixed triples and raises the guaranteed all-nonzero acceptance fraction from $0.288788$ to $0.320731$. The ten-position one-zero matching and the 28-step walk are unchanged.

[Method and counting proof](versions/v3/METHOD.md) · [Plane enumeration](versions/v3/planes.py) · [Certificates](versions/v3/certificate.json) · [Axiom audit](versions/v3/Audit.lean)

### Reproduce v3

Use the [pinned toolchain](versions/v3/lean-toolchain), Git, Python 3.11 or newer, and the mathlib cache. Start at the repository root.

```bash
sha256sum -c SHA256SUMS
cd versions/v3
python3 direct.py
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' CapSetLowerBound/*.lean | sort -u)
lake env python3 replay.py
```

The replay runs the table and fraction checks and rebuilds all 28 project modules in a fresh directory. [Audit.lean](versions/v3/Audit.lean) requires exactly `propext`, `Classical.choice` and `Quot.sound` for each of four theorems. In the namespace `C4aCapSet`, `lower_v3` proves the rational bound, `growth_v3` includes convergence and comparison with v2, and `strict_v3` and `above_222967897` give $\Lambda>2.22967915908$ and $\Lambda>2.22967897$, respectively. Two Python programs recompute the witnesses using different walk directions. The formal proof does not depend on either program.

### Versions

| Version | Certified lower bound | Proof and method | Verification |
| --- | ---: | --- | --- |
| [v3](versions/v3/) | 2.22967915909 | [Method](versions/v3/METHOD.md) · [Lean](versions/v3/Solution.lean) | [UTC replay](versions/v3/verification.txt) · [Provenance](versions/v3/provenance.json) |
| [v2](versions/v2/) | 2.22967738323 | [Method](versions/v2/METHOD.md) · [Lean](versions/v2/Solution.lean) | [UTC replay](versions/v2/verification.txt) · [Provenance](versions/v2/provenance.json) |
| [v1](versions/v1/) | 2.22967576593 | [Method](versions/v1/METHOD.md) · [Lean](versions/v1/Solution.lean) · [Search](versions/v1/search.py) | [UTC replay](versions/v1/verification.txt) · [Provenance](versions/v1/provenance.json) |

New certified improvements belong in successive version directories. Each entry retains its proof, parameters and verification record.

### Sources and license

- ZeHua Lu, [arXiv:2611.30110](https://arxiv.org/abs/2611.30110), for the two-color recursion, cone filling and spectral framework.
- [math-optimization-problems/c4a-cap-set-constant](https://github.com/math-optimization-problems/c4a-cap-set-constant/tree/ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4/lower-bound-lean), for the 28-step gadget and the underlying Lean formalization. See [NOTICE](NOTICE.md) for attribution and the exact changes.
- [Optimization Problems, constant 4a](https://teorth.github.io/optimizationproblems/constants/4a.html), for background.

Prepared with AI assistance. Distributed under [CC BY-NC-SA 4.0](LICENSE).
