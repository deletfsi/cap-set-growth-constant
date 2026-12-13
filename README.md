# Cap set growth constant

**v4 · Lean 4.36.0 · $\Lambda \ge 2.22969266$**

Let $r_3(n)$ denote the largest size of a subset of $\mathbb F_3^n$ such that $a+b+c=0$ implies $a=b=c$. The [v4 theorem](versions/v4/FlagSolution.lean) proves

$$
\Lambda=\lim_{n\to\infty}r_3(n)^{1/n}
=\sup_{n\ge1}r_3(n)^{1/n}
\ \ge\ \frac{222969266}{10^8}
\ >\ \frac{222967915909}{10^{11}}.
$$

The bound improves on [v3](versions/v3/) by exactly $0.00001350091$ and on the [pinned reference theorem](https://github.com/math-optimization-problems/c4a-cap-set-constant/blob/97f60ca091d9f6f9d5df9c82771bfe30b957b50b/lower-bound-lean/CapSetLowerBound/BootstrapCertsAndMain.lean#L583-L585) by $0.00001899249$. These comparisons concern the specified sources. No claim of optimality or global priority is made.

### What changed in v4

A pair of binary rows records which line in a plane appears during elimination. This lets the rule distinguish extensions that have the same pivot positions. A seven-row window split into blocks of widths $1,2,2,1,1$ selects 114 extensions across 200 profiles. Its exact conditional acceptance is $90979456/2^{28}$. The finite prefix gives a uniform one-zero weight factor of $10661655/33554432$.

The proof uses a common random sample for all words, rules out three-way conflicts on nested subspaces and constrains block sums with a translated cap set. Four independently chosen block lengths feed the inherited 28-step walk.

[Method](versions/v4/METHOD.md) · [Flag table](versions/v4/flag.json) · [Prices](versions/v4/prices.json) · [Verification](versions/v4/verification.txt)

### Reproduce v4

Keep the complete repository. Version 4 imports v3 directly and uses its pinned mathlib environment. Start at the repository root with Git, Lean 4.36.0, Python 3.11 or newer and a C++17 compiler supporting `__uint128_t` under the name `g++`.

```bash
sha256sum -c SHA256SUMS
cd versions/v3
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' CapSetLowerBound/*.lean | sort -u)
lake env python3 -B ../v4/replay.py
```

The script runs both versions' finite checks and rebuilds 52 project modules in a fresh directory. It checks the exact output of [Audit.lean](versions/v3/Audit.lean) and [AuditV4.lean](versions/v4/AuditV4.lean). In namespace `C4aCapSet`, `lower_v4` gives the stated rational lower bound, `strict_v4` proves $\Lambda>2.2296926$, and `growth_v4` includes convergence and comparison with v3. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. All finite checks needed for the proof are internal to Lean.

### Versions

| Version | Certified lower bound | Proof and method | Verification |
| --- | ---: | --- | --- |
| [v4](versions/v4/) | 2.22969266 | [Method](versions/v4/METHOD.md) · [Lean](versions/v4/FlagSolution.lean) · [Search](versions/v4/search_flags.py) | [UTC replay](versions/v4/verification.txt) · [Provenance](versions/v4/provenance.json) |
| [v3](versions/v3/) | 2.22967915909 | [Method](versions/v3/METHOD.md) · [Lean](versions/v3/Solution.lean) | [UTC replay](versions/v3/verification.txt) · [Provenance](versions/v3/provenance.json) |
| [v2](versions/v2/) | 2.22967738323 | [Method](versions/v2/METHOD.md) · [Lean](versions/v2/Solution.lean) | [UTC replay](versions/v2/verification.txt) · [Provenance](versions/v2/provenance.json) |
| [v1](versions/v1/) | 2.22967576593 | [Method](versions/v1/METHOD.md) · [Lean](versions/v1/Solution.lean) · [Search](versions/v1/search.py) | [UTC replay](versions/v1/verification.txt) · [Provenance](versions/v1/provenance.json) |

New certified improvements belong in successive version directories. Each entry retains its proof, parameters and verification record.

### Sources and license

- ZeHua Lu, [arXiv:2611.30110](https://arxiv.org/abs/2611.30110), for the two-color recursion, cone filling and spectral framework.
- [math-optimization-problems/c4a-cap-set-constant](https://github.com/math-optimization-problems/c4a-cap-set-constant/tree/ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4/lower-bound-lean), for the 28-step gadget and the underlying Lean formalization. See [NOTICE](NOTICE.md) for attribution and the exact changes.
- [Optimization Problems, constant 4a](https://teorth.github.io/optimizationproblems/constants/4a.html), for background.

Prepared with AI assistance. Distributed under [CC BY-NC-SA 4.0](LICENSE).
