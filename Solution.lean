module
public import WindowMass
public import WheelProof

/-!
# A cap set bound from binary flags with block widths 1,2,2,1,1
The table is checked in the kernel. The argument works even if the map
on a residual subspace is not injective.
-/

@[expose] public section
namespace C4aCapSet
open Filter Topology

theorem Flag.window (b : ℕ) : Flag.Window b :=
  ⟨Flag.Sample b, inferInstance, fun u => Flag.flagMatch (Flag.packRows u),
   Fintype.card_pos, fun u => Flag.safe_flag (Flag.packRows u), Flag.window_quality⟩

theorem Flag.fill_v4 : Flag.NeedFill := by
  have h (b : ℕ) (hb : 7 ≤ b) : Flag.HasBlock b :=
    Flag.of_local hb (Flag.local_of_row (Flag.row_from_window (Flag.window b)))
  exact Flag.flag_prices (h 253 (by decide)) (h 647 (by decide))
    (h 143 (by decide)) (h 184 (by decide))

theorem lower_v4 : (222969266 / 100000000 : ℝ) ≤ capSetConstant := by
  simpa [Flag.cert] using Flag.outer Flag.fill_v4

theorem strict_v4 : (22296926 / 10000000 : ℝ) < capSetConstant :=
  lt_of_lt_of_le (by norm_num) lower_v4

theorem growth_v4 :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (222967915909 / 100000000000 : ℝ) < 222969266 / 100000000 ∧
    (222969266 / 100000000 : ℝ) ≤ capSetConstant :=
  ⟨rootRate_tendsto, by norm_num, lower_v4⟩


/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v1 : (222967576593 / 100000000000 : ℝ) ≤ capSetConstant :=
  le_trans (by norm_num) lower_v4

/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v2 : (222967738323 / 100000000000 : ℝ) ≤ capSetConstant :=
  le_trans (by norm_num) lower_v4

/-- The earlier numerical lower bound, here deduced from the stronger theorem. -/
theorem old_bound_v3 : (222967915909 / 100000000000 : ℝ) ≤ capSetConstant :=
  le_trans (by norm_num) lower_v4

end C4aCapSet
