# A lower bound of 2.22969266 on the cap set growth constant via binary subspace flags

WU ([deletfsi](https://github.com/deletfsi))

Let r(n) be the largest size of a subset of the n-dimensional vector space over the field of three elements in which every zero-sum triple is diagonal. The sequence r(n)^(1/n) converges to its supremum over positive dimensions. Its limit is at least 2.22969266, strictly improving the earlier lower bound 2.22967915909.

A common random sample of linear forms cuts nested binary subspaces. Seven rows in blocks of widths 1, 2, 2, 1, 1 distinguish lines inside two-dimensional blocks. The rule selects 114 extensions across 200 profiles. The proof checks the compatibility and mass of the selected family, uses it in the inherited filling and walk construction, then applies the limit theorem.

The [source release](https://github.com/deletfsi/cap-set-growth-constant/tree/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v4) includes the [construction](https://github.com/deletfsi/cap-set-growth-constant/tree/39a732e2b70092dc748e480d9ffdb79ef74fb9a7/versions/v4/METHOD.md) and separate certificate checks. The development adapts the [28-step formalization](https://github.com/math-optimization-problems/c4a-cap-set-constant/tree/ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4/lower-bound-lean) and uses the two-colour construction of [ZeHua Lu](https://arxiv.org/abs/2611.30110) as described in the notice. The problem is [constant 4a](https://teorth.github.io/optimizationproblems/constants/4a.html).

## Scope and verification

The primary result is growth_v4. The old_bound declarations give weaker numerical consequences by transitivity. They do not reproduce earlier versions of the construction. The exact growth constant and optimality of the search remain open.

The [statement](Challenge.lean) imports only Mathlib modules. Its deliberate proof holes specify the tasks for Comparator. The [proof](Solution.lean) uses the included Lean sources. [Comparator](comparator.json) checks `C4aCapSet.growth_v4`, `C4aCapSet.old_bound_v1`, `C4aCapSet.old_bound_v2`, `C4aCapSet.old_bound_v3`. Its only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

With Lean 4.36.0 and the committed dependency manifest, run the following from the project root.

```sh
lake exe cache get $(git grep -h '^public import Mathlib[.]' -- '*.lean' | awk '{print $3}' | sort -u)
lake build Challenge Solution
lake comparator --config comparator.json
```

The GitHub workflow calls the full Palomar mechanical preflight on the exact branch commit. A successful run is distinct from a public registration. This branch is a standalone verification snapshot. It is not intended to be merged into the multiversion release tree.

## Provenance

The original release includes a Lean axiom audit and numerical replay. No independent human review of this comparison snapshot is claimed.

WU used OpenAI Codex in the research, formalization, checks, and presentation. See [metadata](formalization.yaml) and [credit and licensing](NOTICE.md). The project license is [CC-BY-NC-SA-4.0](LICENSE). Upstream rights and notices are preserved.
