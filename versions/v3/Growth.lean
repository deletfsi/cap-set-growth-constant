module

public import CapSetLowerBound.CapBasicsAndSlots

@[expose] public section
namespace C4aCapSet

open Filter Topology

/-- The sequence in the definition of the exponential growth rate. -/
noncomputable def rootRate (n : ℕ) : ℝ := (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)

/-- Product padding converts the supremum into an ordinary limit over all n. -/
theorem rootRate_tendsto : Tendsto rootRate atTop (𝓝 capSetConstant) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpos : 0 < capSetConstant := lt_of_lt_of_le (by norm_num) two_le_capSetConstant
    obtain ⟨x, hx, hxc⟩ := exists_between (max_lt ha hpos)
    have hax := (max_lt_iff.mp hx).1
    have hx0 := (max_lt_iff.mp hx).2
    obtain ⟨z, hxz, hzc⟩ := exists_between hxc
    obtain ⟨L, hL, hlower⟩ := exists_Lz_lower (hx0.trans hxz) hzc
    have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hx0).mpr hxz)
    filter_upwards [ht.eventually_gt_atTop L, eventually_ge_atTop 1] with n hn hn1
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, lt_div_iff₀ (pow_pos hx0 n)] at hn
    have hxn : x ^ n ≤ (maxCapSet n : ℝ) := by
      apply le_trans _ (hlower n)
      rw [le_div_iff₀ hL, mul_comm]
      exact hn.le
    have hroot := Real.rpow_le_rpow (pow_pos hx0 n).le hxn (inv_pos.mpr hn0).le
    rw [← Real.rpow_natCast_mul hx0.le, mul_inv_cancel₀ hn0.ne', Real.rpow_one] at hroot
    exact hax.trans_le hroot
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact lt_of_le_of_lt (rate_le_capSetConstant hn) ha

end C4aCapSet
