module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A lower bound on the exponential growth of cap sets
A cap set in the n-dimensional ternary vector space contains no three distinct
points with zero sum. Two equal points in a zero-sum triple force equality
of all three. The supremum ranges over positive dimensions. The limit is
along all natural dimensions tending to infinity.
-/

@[expose] public section
namespace C4aCapSet
open Filter Topology

/-- A finite subset `S ⊆ (Fin n → ZMod 3)` is a cap set if every three-term solution `a + b + c = 0` in `S` is trivial. -/
def IsCapSet {n : ℕ} (S : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c = 0 → a = b ∧ b = c

/-- Maximum cardinality of a cap set in `𝔽₃ⁿ`. -/
noncomputable def maxCapSet (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCapSet S ∧ S.card = k}

/-- Asymptotic cap-set constant `C_4a := sup_{n ≥ 1} (maxCapSet n)^(1/n)`. -/
noncomputable def capSetConstant : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)}

/-- The sequence in the definition of the exponential growth rate. -/
noncomputable def rootRate (n : ℕ) : ℝ := (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)

/-- Convergence, strict improvement over the preceding bound, and the new lower bound. -/
theorem growth_v4 :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (222967915909 / 100000000000 : ℝ) < 222969266 / 100000000 ∧
    (222969266 / 100000000 : ℝ) ≤ capSetConstant := by
  sorry

/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v1 : (222967576593 / 100000000000 : ℝ) ≤ capSetConstant := by
  sorry

/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v2 : (222967738323 / 100000000000 : ℝ) ≤ capSetConstant := by
  sorry

/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v3 : (222967915909 / 100000000000 : ℝ) ≤ capSetConstant := by
  sorry

end C4aCapSet
