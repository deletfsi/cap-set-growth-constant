module
public import Solution
@[expose] public section
/- The spectral argument follows v1. FlagFill and FlagGoal discharge its
   filling conditions. See the repository NOTICE for attribution. -/
namespace C4aCapSet.Flag
open Filter Topology
set_option maxHeartbeats 4000000
private lemma eig_lower_row {k0 k1 v0 v1 vw lam_n : Nat}
    {hc1000 : (0 : ℝ) < cScale ^ 1000} {r0 r1 : ℝ}
    (hdiv : lam_n * vw ≤ k0 * v0 + k1 * v1)
    (h0 : fpReal k0 ≤ r0 / cScale ^ 1000) (h1 : fpReal k1 ≤ r1 / cScale ^ 1000) :
    cScale ^ 1000 * fpReal lam_n * (vw : ℝ) ≤ r0 * (v0 : ℝ) + r1 * (v1 : ℝ) := by
  have hr0 := (le_div_iff₀ hc1000).1 h0
  have hr1 := (le_div_iff₀ hc1000).1 h1
  have hR : fpReal lam_n * (vw : ℝ) ≤ fpReal k0 * (v0 : ℝ) + fpReal k1 * (v1 : ℝ) := by
    unfold fpReal
    have hcast : (lam_n : ℝ) * (vw : ℝ) ≤ (k0 : ℝ) * (v0 : ℝ) + (k1 : ℝ) * (v1 : ℝ) := by
      exact_mod_cast hdiv
    have hdivR := div_le_div_of_nonneg_right hcast fpScale_pos.le
    linarith only [hdivR,
      show ((k0 : ℝ) * (v0 : ℝ) + (k1 : ℝ) * (v1 : ℝ)) / (fpScale : ℝ) =
        (k0 : ℝ) / (fpScale : ℝ) * (v0 : ℝ) + (k1 : ℝ) / (fpScale : ℝ) * (v1 : ℝ) by ring,
      show ((lam_n : ℝ) * (vw : ℝ)) / (fpScale : ℝ) = (lam_n : ℝ) / (fpScale : ℝ) * (vw : ℝ) by ring]
  have hm := mul_le_mul_of_nonneg_left hR hc1000.le
  have hc0 := mul_le_mul_of_nonneg_right hr0 (Nat.cast_nonneg (α := ℝ) v0)
  have hc1 := mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg (α := ℝ) v1)
  linarith only [hm, hc0, hc1]

private lemma eig_upper_row {m0 m1 v0 v1 vw lam_n : Nat}
    {hc1000 : (0 : ℝ) < cScale ^ 1000} {r0 r1 : ℝ}
    (hvw : 0 < vw) (hle : (m0 * v0 + m1 * v1 + vw - 1) / vw ≤ lam_n)
    (h0 : r0 / cScale ^ 1000 ≤ fpReal m0) (h1 : r1 / cScale ^ 1000 ≤ fpReal m1) :
    r0 * (v0 : ℝ) + r1 * (v1 : ℝ) ≤ cScale ^ 1000 * fpReal lam_n * (vw : ℝ) := by
  have hr0 := (div_le_iff₀ hc1000).1 h0
  have hr1 := (div_le_iff₀ hc1000).1 h1
  have hceil : m0 * v0 + m1 * v1 ≤ lam_n * vw := by
    have h1' : m0 * v0 + m1 * v1 ≤ ((m0 * v0 + m1 * v1 + vw - 1) / vw) * vw := by
      have hd := Nat.div_add_mod (m0 * v0 + m1 * v1 + vw - 1) vw
      have hm := Nat.mod_lt (m0 * v0 + m1 * v1 + vw - 1) hvw
      rw [mul_comm] at hd; omega
    exact le_trans h1' (Nat.mul_le_mul_right vw hle)
  have hR : fpReal m0 * (v0 : ℝ) + fpReal m1 * (v1 : ℝ) ≤ fpReal lam_n * (vw : ℝ) := by
    unfold fpReal
    have hcast : (m0 : ℝ) * (v0 : ℝ) + (m1 : ℝ) * (v1 : ℝ) ≤ (lam_n : ℝ) * (vw : ℝ) := by
      exact_mod_cast hceil
    have hdivR := div_le_div_of_nonneg_right hcast fpScale_pos.le
    linarith only [hdivR,
      show ((m0 : ℝ) * (v0 : ℝ) + (m1 : ℝ) * (v1 : ℝ)) / (fpScale : ℝ) =
        (m0 : ℝ) / (fpScale : ℝ) * (v0 : ℝ) + (m1 : ℝ) / (fpScale : ℝ) * (v1 : ℝ) by ring,
      show ((lam_n : ℝ) * (vw : ℝ)) / (fpScale : ℝ) = (lam_n : ℝ) / (fpScale : ℝ) * (vw : ℝ) by ring]
  have hm := mul_le_mul_of_nonneg_left hR hc1000.le
  have hc0 := mul_le_mul_of_nonneg_right hr0 (Nat.cast_nonneg (α := ℝ) v0)
  have hc1 := mul_le_mul_of_nonneg_right hr1 (Nat.cast_nonneg (α := ℝ) v1)
  linarith only [hm, hc0, hc1]

/-- Soundness of the opaque Perron–Frobenius spectral checker `checkKSpec`. -/
private theorem checkKSpec_sound (c : StepCert) (K_all K_b1 K_b2 Km Kp : Mat2N)
    {X Y c_fill : ℝ}
    (hv00 : 0 < c.v00) (hv01 : 0 < c.v01) (hvm0 : 0 < c.vm0) (hvm1 : 0 < c.vm1)
    (hvp0 : 0 < c.vp0) (hvp1 : 0 < c.vp1) (htn : 0 < c.tn) (htd : 0 < c.td)
    (hX : 0 < X) (hY : 0 < Y) (hc_fill : 0 < c_fill)
    (hfill : ∀ A B : ℕ, 9 * B ≤ 718 * A → 6 * A ≤ 137 * B →
      ∃ C, IsValidOpenCap alphabet7DSpec.ValidA alphabet7DSpec.ValidB A B C ∧
        c_fill * X ^ A * Y ^ B ≤ (C.card : ℝ))
    (hK : checkKSpec c K_all K_b1 K_b2 Km Kp = true)
    (hK0_raw : ∀ a b : Bool,
      fpReal (K_all.entry a b) - fpReal (K_b1.entry a b) - fpReal (K_b2.entry a b) ≤
        K_exact X Y a b / cScale ^ 1000)
    (hKm_le : ∀ a b : Bool,
      K_exact (X * tTilt ^ (-718 : ℤ)) (Y * tTilt ^ (9 : ℤ)) a b / cScale ^ 1000 ≤ fpReal (Km.entry a b))
    (hKp_le : ∀ a b : Bool,
      K_exact (X * tTilt ^ (6 : ℤ)) (Y * tTilt ^ (-137 : ℤ)) a b / cScale ^ 1000 ≤ fpReal (Kp.entry a b)) :
    (c.tn : ℝ) / (c.td : ℝ) ≤ capSetConstant := by
  unfold checkKSpec at hK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hK
  rcases hK with ⟨⟨⟨⟨hKp00, hKp01⟩, hKp10⟩, hKp11⟩, ⟨⟨⟨hlam0_pos, hlamm_lt⟩, hlamp_lt⟩, htgt1000⟩⟩
  set tgt : ℝ := (c.tn : ℝ) / (c.td : ℝ)
  have htgt : 0 < tgt := div_pos (Nat.cast_pos.2 htn) (Nat.cast_pos.2 htd)
  let K0N : Mat2N :=
    ⟨K_all.m00 - (K_b1.m00 + K_b2.m00), K_all.m01 - (K_b1.m01 + K_b2.m01),
     K_all.m10 - (K_b1.m10 + K_b2.m10), K_all.m11 - (K_b1.m11 + K_b2.m11)⟩
  have hK0_le : ∀ a b : Bool, 0 < K0N.entry a b ∧ fpReal (K0N.entry a b) ≤ K_exact X Y a b / cScale ^ 1000 := by
    intro a b
    have hlt : K_b1.entry a b + K_b2.entry a b < K_all.entry a b := by
      cases a <;> cases b <;> assumption
    have hsub : fpReal (K0N.entry a b) = fpReal (K_all.entry a b) - fpReal (K_b1.entry a b) - fpReal (K_b2.entry a b) := by
      have hent : K0N.entry a b = K_all.entry a b - (K_b1.entry a b + K_b2.entry a b) := by
        cases a <;> cases b <;> rfl
      rw [hent]
      have hadd : (K_all.entry a b - (K_b1.entry a b + K_b2.entry a b)) + (K_b1.entry a b + K_b2.entry a b) =
          K_all.entry a b := Nat.sub_add_cancel hlt.le
      have hR := congrArg fpReal hadd
      rw [fpReal_add, fpReal_add] at hR; linarith only [hR]
    refine ⟨by cases a <;> cases b <;> dsimp [K0N, Mat2N.entry] <;> omega, ?_⟩
    rw [hsub]; exact hK0_raw a b
  set lam0_n := min ((K0N.m00 * c.v00 + K0N.m01 * c.v01) / c.v00) ((K0N.m10 * c.v00 + K0N.m11 * c.v01) / c.v01)
  set lamm_n := max ((Km.m00 * c.vm0 + Km.m01 * c.vm1 + c.vm0 - 1) / c.vm0)
                    ((Km.m10 * c.vm0 + Km.m11 * c.vm1 + c.vm1 - 1) / c.vm1)
  set lamp_n := max ((Kp.m00 * c.vp0 + Kp.m01 * c.vp1 + c.vp0 - 1) / c.vp0)
                    ((Kp.m10 * c.vp0 + Kp.m11 * c.vp1 + c.vp1 - 1) / c.vp1)
  have hc1000_pos : (0 : ℝ) < cScale ^ 1000 := pow_pos cScale_pos 1000
  let v0 : Bool → ℝ := fun a => if a then (c.v01 : ℝ) else (c.v00 : ℝ)
  let vm : Bool → ℝ := fun a => if a then (c.vm1 : ℝ) else (c.vm0 : ℝ)
  let vp : Bool → ℝ := fun a => if a then (c.vp1 : ℝ) else (c.vp0 : ℝ)
  have hlam0_posR : (0 : ℝ) < fpReal lam0_n := div_pos (Nat.cast_pos.2 hlam0_pos) fpScale_pos
  refine spectral_lower_bound_AB28 alphabet7DSpec hX hY tTilt_gt_one htgt hc_fill hfill
    (v0 := v0) (vm := vm) (vp := vp)
    (fun a => by cases a <;> simp [v0, Nat.cast_pos, hv00, hv01])
    (fun a => by cases a <;> simp [vm, Nat.cast_pos, hvm0, hvm1])
    (fun a => by cases a <;> simp [vp, Nat.cast_pos, hvp0, hvp1])
    (lam0 := cScale ^ 1000 * fpReal lam0_n)
    (lamm := cScale ^ 1000 * fpReal lamm_n)
    (lamp := cScale ^ 1000 * fpReal lamp_n)
    (mul_pos hc1000_pos hlam0_posR)
    (mul_nonneg hc1000_pos.le (fpReal_nonneg _))
    (mul_nonneg hc1000_pos.le (fpReal_nonneg _))
    (mul_lt_mul_of_pos_left (fpReal_strictMono hlamm_lt) hc1000_pos)
    (mul_lt_mul_of_pos_left (fpReal_strictMono hlamp_lt) hc1000_pos)
    ?_ ?_ ?_ ?_ ?_
  · have hrat : tgt / cScale ≤ fpReal (ratUp (c.tn * 100) (c.td * 223)) := by
      have heq : tgt / cScale = ((c.tn * 100 : Nat) : ℝ) / ((c.td * 223 : Nat) : ℝ) := by
        dsimp [tgt, cScale]; push_cast; ring
      rw [heq]; exact le_fpReal_ratUp (Nat.mul_pos htd (by decide))
    have hpow : (tgt / cScale) ^ 1000 ≤ fpReal lam0_n :=
      le_trans (le_fpReal_fpowUp (div_nonneg htgt.le cScale_pos.le) hrat (by decide)) (fpReal_mono htgt1000)
    rw [div_pow, div_le_iff₀ hc1000_pos] at hpow
    rw [mul_comm] at hpow; exact hpow
  · intro a b
    have ⟨hpos, hle⟩ := hK0_le a b
    exact (div_pos_iff_of_pos_right hc1000_pos).1
      (lt_of_lt_of_le (div_pos (Nat.cast_pos.2 hpos) fpScale_pos) hle)
  · intro a; rw [Fintype.sum_bool, add_comm]
    cases a
    · simp only [v0, Bool.false_eq_true, ↓reduceIte]
      exact eig_lower_row (hc1000 := hc1000_pos)
        (le_trans (Nat.mul_le_mul_right c.v00 (min_le_left _ _)) (Nat.div_mul_le_self _ _))
        (hK0_le false false).2 (hK0_le false true).2
    · simp only [v0, ↓reduceIte]
      exact eig_lower_row (hc1000 := hc1000_pos)
        (le_trans (Nat.mul_le_mul_right c.v01 (min_le_right _ _)) (Nat.div_mul_le_self _ _))
        (hK0_le true false).2 (hK0_le true true).2
  · intro a; rw [Fintype.sum_bool, add_comm]
    cases a
    · simp only [vm, Bool.false_eq_true, ↓reduceIte]
      exact eig_upper_row (hc1000 := hc1000_pos) hvm0 (le_max_left _ _) (hKm_le false false) (hKm_le false true)
    · simp only [vm, ↓reduceIte]
      exact eig_upper_row (hc1000 := hc1000_pos) hvm1 (le_max_right _ _) (hKm_le true false) (hKm_le true true)
  · intro a; rw [Fintype.sum_bool, add_comm]
    cases a
    · simp only [vp, Bool.false_eq_true, ↓reduceIte]
      exact eig_upper_row (hc1000 := hc1000_pos) hvp0 (le_max_left _ _) (hKp_le false false) (hKp_le false true)
    · simp only [vp, ↓reduceIte]
      exact eig_upper_row (hc1000 := hc1000_pos) hvp1 (le_max_right _ _) (hKp_le true false) (hKp_le true true)


def cert : StepCert :=
  { zn := 222967576592, zd := 100000000000
    sn := 10039567227700, sd := 10000000000000
    vn := 10015477485627, vd := 10000000000000
    pn := 10070162323929, pd := 10000000000000
    qn := 10054445267106, qd := 10000000000000
    v00 := 1000000000000, v01 := 895629974197
    vm0 := 1000000000000, vm1 := 617730694195
    vp0 := 1000000000000, vp1 := 951060448109
    tn := 222969266, td := 100000000 }

def test (c : StepCert) : Bool :=
  let X_lo := ratDown 16164833856 100000000
  let X_hi := ratUp 16164833856 100000000
  let Y_lo := ratDown 12869689941 100000000
  let Y_hi := ratUp 12869689941 100000000
  let K_all := computeKUnwindowedDown X_lo Y_lo
  let K_b1 := computeKBad1DUp X_hi Y_hi sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0))
  let K_b2 := computeKBad1DUp X_hi Y_hi sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s))
  let Km := computeKUnwindowedUp (fmulUp X_hi tm718Up) (fmulUp Y_hi tp9Up)
  let Kp := computeKUnwindowedUp (fmulUp X_hi tp6Up) (fmulUp Y_hi tm137Up)
  checkKSpec c K_all K_b1 K_b2 Km Kp

theorem loss1 :
    computeKBad1DUp (ratUp 16164833856 100000000) (ratUp 12869689941 100000000)
    sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0)) =
    ⟨79516225189195247, 136629493182043331, 118744423044444861, 193448638659779370⟩ := by decide +kernel

theorem loss2 :
    computeKBad1DUp (ratUp 16164833856 100000000) (ratUp 12869689941 100000000)
    sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s)) =
    ⟨129069019362914894, 162543899614280075, 116778019309523973, 153495140943213049⟩ := by decide +kernel

theorem test_ok : test cert = true := by
  unfold test
  dsimp only
  rw [loss1, loss2]
  decide +kernel

noncomputable def X : ℝ := (16164833856 : ℕ) / (100000000 : ℝ)
noncomputable def Y : ℝ := (12869689941 : ℕ) / (100000000 : ℝ)
def NeedFill : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A B : ℕ,
    ∃ C, IsValidOpenCap alphabet7DSpec.ValidA alphabet7DSpec.ValidB A B C ∧
      c * X ^ A * Y ^ B ≤ (C.card : ℝ)

theorem outer (h : NeedFill) : (cert.tn : ℝ) / cert.td ≤ capSetConstant := by
  obtain ⟨c_fill, hc_fill, hf⟩ := h
  have hfill := fun (A B : ℕ) (_ : 9 * B ≤ 718 * A) (_ : 6 * A ≤ 137 * B) => hf A B
  have hX : 0 < X := by unfold X; norm_num
  have hY : 0 < Y := by unfold Y; norm_num
  have hXl : fpReal (ratDown 16164833856 100000000) ≤ X := by
    simpa [X] using fpReal_ratDown_le (num := 16164833856) (den := 100000000) (by decide)
  have hXh : X ≤ fpReal (ratUp 16164833856 100000000) := by
    simpa [X] using le_fpReal_ratUp (num := 16164833856) (den := 100000000) (by decide)
  have hYl : fpReal (ratDown 12869689941 100000000) ≤ Y := by
    simpa [Y] using fpReal_ratDown_le (num := 12869689941) (den := 100000000) (by decide)
  have hYh : Y ≤ fpReal (ratUp 12869689941 100000000) := by
    simpa [Y] using le_fpReal_ratUp (num := 12869689941) (den := 100000000) (by decide)
  have hKspec := test_ok
  unfold test at hKspec
  dsimp only at hKspec
  have hXm_hi := le_trans (mul_le_mul hXh le_fpReal_tm718Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hYm_hi := le_trans (mul_le_mul hYh le_fpReal_tp9Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hXp_hi := le_trans (mul_le_mul hXh le_fpReal_tp6Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hYp_hi := le_trans (mul_le_mul hYh le_fpReal_tm137Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  exact checkKSpec_sound cert _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)  hX hY hc_fill hfill hKspec
    (K0_1d_incl_excl_le_K_exact hX.le hY.le hXl hXh hYl hYh)
    (K_exact_div_le_unwindowedUp (by unfold tTilt; positivity) (by unfold tTilt; positivity) hXm_hi hYm_hi)
    (K_exact_div_le_unwindowedUp (by unfold tTilt; positivity) (by unfold tTilt; positivity) hXp_hi hYp_hi)

theorem conditional_growth (h : NeedFill) :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (22296926 / 10000000 : ℝ) < capSetConstant := by
  refine ⟨rootRate_tendsto, lt_of_lt_of_le ?_ (outer h)⟩
  norm_num [cert]

#print axioms test_ok
#print axioms conditional_growth
end C4aCapSet.Flag
