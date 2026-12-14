# Verification snapshot

The original notice below describes the source release. This branch collects the proof modules at the root, adds an independent statement, and deduces earlier numerical bounds as corollaries. The v3 entry module is renamed WalkV3 and FlagSolution becomes Solution. The source release retains the search and separate numerical checks.

# Attribution and changes

The Lean development adapts *Cap Set Constant Lower Bound (C_4a)* by the contributors to [math-optimization-problems/c4a-cap-set-constant](https://github.com/math-optimization-problems/c4a-cap-set-constant), commit [ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4](https://github.com/math-optimization-problems/c4a-cap-set-constant/commit/ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4), published under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The [license](LICENSE) is reproduced from that commit. The upstream authors retain their rights. No endorsement is implied.

The source directory was [lower-bound-lean](https://github.com/math-optimization-problems/c4a-cap-set-constant/tree/ed2d37c4b7e28f88e3c1242acb6db4d3c2bd34d4/lower-bound-lean). In v1, 20 files under `CapSetLowerBound/` are unchanged. Two modules have been modified.

- `Gadget28Sync.lean` replaces the local step scores and head functions with six-class tables. The triple test and synchronization argument are inherited.
- `BootstrapCertsAndMain.lean` retains the checker and its soundness proof. The old numeric instances and conclusion have been removed.

`Solution.lean` gives new witnesses, eight kernel-checked loss matrices, the resulting inequalities and the final comparison. `Growth.lean` connects the supremum with the ordinary limit. The project configuration uses the earlier dependency revisions and updates the package name in the lockfile. The original challenge template is outside the proof and is omitted.

The Python discovery and replay code, method note, and verification records accompany the new proof. The original work and this adaptation used AI assistance. The entire adaptation is available under the same license. The material is provided without warranty.

## Version 2

Version 2 adapts [v1](https://github.com/deletfsi/cap-set-growth-constant/tree/9ec6ab64b0dc072205dbf4f0bcfd67527def1a12/versions/v1), under the same CC BY-NC-SA 4.0 license. The inherited formalization and the changes listed for v1 remain in effect. Relative to v1, 18 of 22 modules in `CapSetLowerBound/` are byte-identical. The four changes are as follows.

- `WindowDPAndMatching.lean` introduces the matching on 10 positions, proves equality of the packed lookup and the list, checks the counts at two ranks, and adapts the prefix and synchronization proofs.
- `PreAcceptSoundAndEta.lean` uses the new window, distinguishes the three-pivot case, and proves the larger uniform acceptance bound.
- `BinGLFullRankAndS1.lean` sets that parameter in the mathematical statement.
- `WeightsAndStepMatrix.lean` updates the corresponding two-sided fixed-point bounds.

The version includes its own search, numerical witnesses, independent verification programs, theorem, audit and verification record. The v1 scoring method and convergence proof remain unchanged. The comparison with the more recent reference commit is numerical. The source attribution above still identifies the original adaptation.

## Version 3

Version 3 adapts [v2](https://github.com/deletfsi/cap-set-growth-constant/tree/31f13067357a8e237af064b931f5fd94bdba61dc/versions/v2) under the same CC BY-NC-SA 4.0 license. The source and modifications for v1 and v2 are identified above. For the broader idea of compatible readers on multiple pivot profiles, see ZeHua Lu, [Appendix C](https://arxiv.org/abs/2611.30110). This implementation uses the affine planes of the binary cube as its entire boundary family.

The three new modules under `CapSetLowerBound/` are `PivotShift.lean` (the binary injection and dual pivots), `Tetrads.lean` (plane masks and reader uniqueness), and `TetradCount.lean` (certified paths and counting). Relative to v2, `NodeColorAndMixed.lean` changes the readers, `NodeRecoveryAndAllNZ.lean` changes recovery and counting, and `WeightsAndStepMatrix.lean` changes both bounds on the resulting price. The other 19 dependency modules and `Growth.lean` are byte-identical. The four numerical witnesses, loss matrices, top-level statements and audit are updated. The new Python checks include an enumeration of reduced bases and an integer calculation of the transfer matrices. AI assistance was used throughout.

## Version 4

Version 4 imports [v3](https://github.com/deletfsi/cap-set-growth-constant/tree/bc0a442ba6b334e616dc3a5aa1d63c9c8f3058df/versions/v3) unchanged. The original source, license and changes for v1 through v3 are recorded above. The new construction uses the two-colour gluing, fiber decomposition and closed walks of ZeHua Lu, [arXiv:2611.30110](https://arxiv.org/abs/2611.30110). The underlying Lean formalization is credited above. This adaptation is distributed under the same CC BY-NC-SA 4.0 license.

- `FlagOuter.lean` adapts the spectral checker and supplies new numerical witnesses. `FlagFill.lean` adapts the fiber arguments from `DimPadAndConeFilling.lean`. `FlagCore.lean` adapts the orientation arguments from `NodeRecoveryAndAllNZ.lean`.
- The new finite selection rule uses binary subspace profiles, simultaneous kernel cuts and an exact two-row averaging identity. `FlagBlock.lean` and `FlagGoal.lean` connect the finite construction to unconditional filling. `FlagSolution.lean` discharges all remaining inputs of the spectral theorem and gives the limit comparison.
- The Python and C++ checks include a separate enumeration of subspaces and two arithmetic replays. The two tilted comparisons use the respective v3 forward and reverse walk routines.

The research, implementation, formalization and presentation were prepared with AI assistance.
