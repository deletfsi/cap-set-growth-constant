module

public import CapSetLowerBound.KMatricesAndInclExcl

/-!
# Soundness of the fixed-point verifier for the modified score functions
Adapted from the upstream file under CC BY-NC-SA 4.0. Certificates are now in Solution.lean.
-/

@[expose] public section

namespace C4aCapSet

section
/-! ## Section 1: Pure-`Nat` Bootstrap Step Certificate Verifier & Soundness -/

/-- Exact rational parameters and positive integer eigenvectors for one bootstrap step. -/
structure StepCert where
  zn : Nat
  zd : Nat
  sn : Nat
  sd : Nat
  vn : Nat
  vd : Nat
  pn : Nat
  pd : Nat
  qn : Nat
  qd : Nat
  v00 : Nat
  v01 : Nat
  vm0 : Nat
  vm1 : Nat
  vp0 : Nat
  vp1 : Nat
  tn : Nat
  td : Nat

/-- Pure-`Nat` Perron–Frobenius spectral checker separated from matrix construction so soundness
proofs treat the five `Mat2N` matrices opaquely without unfolding 13-step polynomial iterations. -/
def checkKSpec (c : StepCert) (K_all K_b1 K_b2 Km Kp : Mat2N) : Bool :=
  let ok_Kpos :=
    decide (K_b1.m00 + K_b2.m00 < K_all.m00) &&
    decide (K_b1.m01 + K_b2.m01 < K_all.m01) &&
    decide (K_b1.m10 + K_b2.m10 < K_all.m10) &&
    decide (K_b1.m11 + K_b2.m11 < K_all.m11)
  let K00 := K_all.m00 - (K_b1.m00 + K_b2.m00)
  let K01 := K_all.m01 - (K_b1.m01 + K_b2.m01)
  let K10 := K_all.m10 - (K_b1.m10 + K_b2.m10)
  let K11 := K_all.m11 - (K_b1.m11 + K_b2.m11)
  let lam0_lo := min ((K00 * c.v00 + K01 * c.v01) / c.v00) ((K10 * c.v00 + K11 * c.v01) / c.v01)
  let lamm_hi := max ((Km.m00 * c.vm0 + Km.m01 * c.vm1 + c.vm0 - 1) / c.vm0)
                     ((Km.m10 * c.vm0 + Km.m11 * c.vm1 + c.vm1 - 1) / c.vm1)
  let lamp_hi := max ((Kp.m00 * c.vp0 + Kp.m01 * c.vp1 + c.vp0 - 1) / c.vp0)
                     ((Kp.m10 * c.vp0 + Kp.m11 * c.vp1 + c.vp1 - 1) / c.vp1)
  let tgt1000_hi := fpowUp (ratUp (c.tn * 100) (c.td * 223)) 1000
  let ok_spec := decide (0 < lam0_lo && lamm_hi < lam0_lo && lamp_hi < lam0_lo && tgt1000_hi ≤ lam0_lo)
  ok_Kpos && ok_spec

/-- Pure-`Init` 64-bit fixed-point boolean checker for one complete `C_4a` bootstrap step. -/
def checkBootstrapStep (c : StepCert) : Bool :=
  let hpos :=
    0 < c.zn && 0 < c.zd && 0 < c.sn && 0 < c.sd && 0 < c.vn && 0 < c.vd &&
    0 < c.pn && 0 < c.pd && 0 < c.qn && 0 < c.qd &&
    0 < c.v00 && 0 < c.v01 && 0 < c.vm0 && 0 < c.vm1 && 0 < c.vp0 && 0 < c.vp1 &&
    0 < c.tn && 0 < c.td
  let z_lo := ratDown c.zn c.zd
  let z_hi := ratUp c.zn c.zd
  let s_lo := ratDown c.sn c.sd
  let s_hi := ratUp c.sn c.sd
  let v_lo := ratDown c.vn c.vd
  let v_hi := ratUp c.vn c.vd
  let p_lo := ratDown c.pn c.pd
  let p_hi := ratUp c.pn c.pd
  let q_lo := ratDown c.qn c.qd
  let q_hi := ratUp c.qn c.qd
  let beta_lo := fdivDown z_lo (3 * fpScale)
  let beta_hi := fdivUp z_hi (3 * fpScale)
  let c_lo := fmulDown (fmulDown (fmulDown beta_lo beta_lo) etaLo) bLo
  let hs_lo := fpowDown s_lo 251
  let hs_hi := fpowUp s_hi 251
  let as_lo := fmulDown (fmulDown beta_lo etaLo) (ratDown 251 22)
  let ok_s := decide (fmulUp hs_hi hs_hi < fmulDown as_lo hs_lo + c_lo)
  let D_lo := 12 * fpScale + 44 * s_lo
  let D_hi := 12 * fpScale + 44 * s_hi
  let hv_lo := fpowDown v_lo 640
  let hv_hi := fpowUp v_hi 640
  let av_lo := fmulDown (fmulDown beta_lo etaLo) (fdivDown (640 * fpScale) D_hi)
  let ok_v := decide (0 < D_hi) && decide (fmulUp hv_hi hv_hi < fmulDown av_lo hv_lo + c_lo)
  let N_lo := 48 * fpScale + 2 * fmulDown D_lo v_lo
  let N_hi := 48 * fpScale + 2 * fmulUp D_hi v_hi
  let x_lo := fdivDown (4 * fpScale + 4 * z_lo) N_hi
  let x_hi := fdivUp (4 * fpScale + 4 * z_hi) N_lo
  let y_lo := ratDown 1 16
  let y_hi := ratUp 1 16
  let h1_lo := fmulDown (fpowDown p_lo 137) (fpowDown q_lo 6)
  let h1_hi := fmulUp (fpowUp p_hi 137) (fpowUp q_hi 6)
  let a1_lo := fmulDown (fmulDown beta_lo etaLo) (137 * x_lo + 6 * y_lo)
  let ok_1 := decide (0 < N_lo && 0 < N_hi) && decide (fmulUp h1_hi h1_hi < fmulDown a1_lo h1_lo + c_lo)
  let U0_lo := fmulDown (fmulDown beta_lo etaLo) (3 * x_lo + 180 * y_lo)
  let U0_hi := fmulUp (fmulUp beta_hi etaHi) (3 * x_hi + 180 * y_hi)
  let R0_lo := fdivDown (fmulDown beta_lo bLo) U0_hi
  let U03_lo := fmulDown (fmulDown U0_lo U0_lo) U0_lo
  let U03_hi := fmulUp (fmulUp U0_hi U0_hi) U0_hi
  let h2_lo := fdivDown (fmulDown (fpowDown p_lo 9) (fpowDown q_lo 718)) U03_hi
  let h2_hi := fdivUp (fmulUp (fpowUp p_hi 9) (fpowUp q_hi 718)) U03_lo
  let a2_lo := fmulDown (fmulDown beta_lo etaLo) (3 * R0_lo + 178 * y_lo)
  let ok_2 := decide (0 < U0_lo && 0 < U0_hi && 0 < U03_lo && 0 < U03_hi) &&
              decide (fmulUp h2_hi h2_hi < fmulDown a2_lo h2_lo + c_lo)
  let X_lo := fmulDown N_lo p_lo
  let X_hi := fmulUp N_hi p_hi
  let Y_lo := 128 * q_lo
  let Y_hi := 128 * q_hi
  let K_all := computeKUnwindowedDown X_lo Y_lo
  let K_b1 := computeKBad1DUp X_hi Y_hi sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0))
  let K_b2 := computeKBad1DUp X_hi Y_hi sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s))
  let Km := computeKUnwindowedUp (fmulUp X_hi tm718Up) (fmulUp Y_hi tp9Up)
  let Kp := computeKUnwindowedUp (fmulUp X_hi tp6Up) (fmulUp Y_hi tm137Up)
  hpos && ok_s && ok_v && ok_1 && ok_2 && checkKSpec c K_all K_b1 K_b2 Km Kp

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

private lemma bootstrapStep_cone_filling (c : StepCert) (hchk : checkBootstrapStep c = true)
    (hzlt : (c.zn : ℝ) / (c.zd : ℝ) < capSetConstant) :
    let N_lo := 48 * fpScale + 2 * fmulDown (12 * fpScale + 44 * ratDown c.sn c.sd) (ratDown c.vn c.vd)
    let N_hi := 48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp c.sn c.sd) (ratUp c.vn c.vd)
    let X : ℝ := (48 + 2 * (12 + 44 * ((c.sn : ℝ) / (c.sd : ℝ))) * ((c.vn : ℝ) / (c.vd : ℝ))) * ((c.pn : ℝ) / (c.pd : ℝ))
    let Y : ℝ := 128 * ((c.qn : ℝ) / (c.qd : ℝ))
    ∃ c_fill : ℝ, 0 < c_fill ∧ 0 < X ∧ 0 < Y ∧
      fpReal (fmulDown N_lo (ratDown c.pn c.pd)) ≤ X ∧
      X ≤ fpReal (fmulUp N_hi (ratUp c.pn c.pd)) ∧
      fpReal (128 * ratDown c.qn c.qd) ≤ Y ∧
      Y ≤ fpReal (128 * ratUp c.qn c.qd) ∧
      ∀ A B : ℕ, 9 * B ≤ 718 * A → 6 * A ≤ 137 * B →
        ∃ C, IsValidOpenCap alphabet7DSpec.ValidA alphabet7DSpec.ValidB A B C ∧
          c_fill * X ^ A * Y ^ B ≤ (C.card : ℝ) := by
  unfold checkBootstrapStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzn, hzd⟩, hsn⟩, hsd⟩, hvn⟩, hvd⟩, hpn⟩, hpd⟩, hqn⟩, hqd⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hok_s⟩, ⟨hD_hi_pos, hok_v⟩⟩, ⟨⟨hN_lo_pos, hN_hi_pos⟩, hok_1⟩⟩,
    ⟨⟨⟨⟨_, hU0_hi_pos⟩, hU03_lo_pos⟩, hU03_hi_pos⟩, hok_2⟩⟩, _⟩
  set z : ℝ := (c.zn : ℝ) / (c.zd : ℝ)
  set s : ℝ := (c.sn : ℝ) / (c.sd : ℝ)
  set v : ℝ := (c.vn : ℝ) / (c.vd : ℝ)
  set p : ℝ := (c.pn : ℝ) / (c.pd : ℝ)
  set q : ℝ := (c.qn : ℝ) / (c.qd : ℝ)
  have hz : 0 < z := div_pos (Nat.cast_pos.2 hzn) (Nat.cast_pos.2 hzd)
  have hs : 0 < s := div_pos (Nat.cast_pos.2 hsn) (Nat.cast_pos.2 hsd)
  have hv : 0 < v := div_pos (Nat.cast_pos.2 hvn) (Nat.cast_pos.2 hvd)
  have hp : 0 < p := div_pos (Nat.cast_pos.2 hpn) (Nat.cast_pos.2 hpd)
  have hq : 0 < q := div_pos (Nat.cast_pos.2 hqn) (Nat.cast_pos.2 hqd)
  have hz_lo : fpReal (ratDown c.zn c.zd) ≤ z := fpReal_ratDown_le hzd
  have hz_hi : z ≤ fpReal (ratUp c.zn c.zd) := le_fpReal_ratUp hzd
  have hs_lo : fpReal (ratDown c.sn c.sd) ≤ s := fpReal_ratDown_le hsd
  have hs_hi : s ≤ fpReal (ratUp c.sn c.sd) := le_fpReal_ratUp hsd
  have hv_lo : fpReal (ratDown c.vn c.vd) ≤ v := fpReal_ratDown_le hvd
  have hv_hi : v ≤ fpReal (ratUp c.vn c.vd) := le_fpReal_ratUp hvd
  have hp_lo : fpReal (ratDown c.pn c.pd) ≤ p := fpReal_ratDown_le hpd
  have hp_hi : p ≤ fpReal (ratUp c.pn c.pd) := le_fpReal_ratUp hpd
  have hq_lo : fpReal (ratDown c.qn c.qd) ≤ q := fpReal_ratDown_le hqd
  have hq_hi : q ≤ fpReal (ratUp c.qn c.qd) := le_fpReal_ratUp hqd
  have h3S : fpReal (3 * fpScale) = 3 := by rw [fpReal_natMul, fpReal_one]; norm_num
  have h3S_pos : 0 < 3 * fpScale := Nat.mul_pos (by decide) fpScale_pos_nat
  have hbeta_lo : fpReal (fdivDown (ratDown c.zn c.zd) (3 * fpScale)) ≤ z / 3 := by
    calc fpReal (fdivDown (ratDown c.zn c.zd) (3 * fpScale))
        ≤ fpReal (ratDown c.zn c.zd) / fpReal (3 * fpScale) := fpReal_fdivDown_le h3S_pos
      _ = fpReal (ratDown c.zn c.zd) / 3 := by rw [h3S]
      _ ≤ z / 3 := div_le_div_of_nonneg_right hz_lo (by norm_num)
  have hbeta_hi : z / 3 ≤ fpReal (fdivUp (ratUp c.zn c.zd) (3 * fpScale)) := by
    calc z / 3 ≤ fpReal (ratUp c.zn c.zd) / 3 := div_le_div_of_nonneg_right hz_hi (by norm_num)
      _ = fpReal (ratUp c.zn c.zd) / fpReal (3 * fpScale) := by rw [h3S]
      _ ≤ fpReal (fdivUp (ratUp c.zn c.zd) (3 * fpScale)) := le_fpReal_fdivUp h3S_pos
  have hη : 0 < etaOpt1 := by unfold etaOpt1; positivity
  set beta_lo := fdivDown (ratDown c.zn c.zd) (3 * fpScale)
  set beta_hi := fdivUp (ratUp c.zn c.zd) (3 * fpScale)
  have hbe_lo : fpReal (fmulDown beta_lo etaLo) ≤ z / 3 * etaOpt1 :=
    le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbeta_lo fpReal_etaLo_le (fpReal_nonneg _) (by positivity))
  have hbe_hi : z / 3 * etaOpt1 ≤ fpReal (fmulUp beta_hi etaHi) :=
    le_trans (mul_le_mul hbeta_hi le_fpReal_etaHi hη.le (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hc_lo : fpReal (fmulDown (fmulDown (fmulDown beta_lo beta_lo) etaLo) bLo) ≤
      (z / 3) ^ 2 * etaOpt1 * bOpt1 := by
    have hbb : fpReal (fmulDown beta_lo beta_lo) ≤ (z / 3) ^ 2 := by
      rw [sq]; exact le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul hbeta_lo hbeta_lo (fpReal_nonneg _) (by positivity))
    have hbbe : fpReal (fmulDown (fmulDown beta_lo beta_lo) etaLo) ≤ (z / 3) ^ 2 * etaOpt1 :=
      le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul hbb fpReal_etaLo_le (fpReal_nonneg _) (by positivity))
    exact le_trans (fpReal_fmulDown_le _ _)
      (mul_le_mul hbbe fpReal_bLo_le (fpReal_nonneg _) (by positivity))
  have h_s : (s ^ 251) ^ 2 < (z / 3 * etaOpt1 * (251 / 22 : ℝ)) * (s ^ 251) + (z / 3) ^ 2 * etaOpt1 * bOpt1 := by
    have hlo : fpReal (fpowDown (ratDown c.sn c.sd) 251) ≤ s ^ 251 := fpReal_fpowDown_le hs.le hs_lo
    have hhi : s ^ 251 ≤ fpReal (fpowUp (ratUp c.sn c.sd) 251) := le_fpReal_fpowUp hs.le hs_hi (by decide)
    have hsq : (s ^ 251) ^ 2 ≤ fpReal (fmulUp (fpowUp (ratUp c.sn c.sd) 251) (fpowUp (ratUp c.sn c.sd) 251)) := by
      rw [sq]; exact le_trans (mul_le_mul hhi hhi (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have ha : fpReal (fmulDown (fmulDown beta_lo etaLo) (ratDown 251 22)) ≤ z / 3 * etaOpt1 * (251 / 22 : ℝ) :=
      le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul hbe_lo (by simpa using fpReal_ratDown_le (num := 251) (den := 22) (by decide))
          (fpReal_nonneg _) (by positivity))
    have hlt := fpReal_strictMono hok_s
    rw [fpReal_add] at hlt
    have hmul : fpReal (fmulDown (fmulDown (fmulDown beta_lo etaLo) (ratDown 251 22))
        (fpowDown (ratDown c.sn c.sd) 251)) ≤ (z / 3 * etaOpt1 * (251 / 22 : ℝ)) * s ^ 251 :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul ha hlo (fpReal_nonneg _) (by positivity))
    linarith only [hsq, hlt, hmul, hc_lo]
  set D : ℝ := 12 + 44 * s
  have hD_pos : 0 < D := by dsimp [D]; linarith only [hs]
  have hD_lo : fpReal (12 * fpScale + 44 * ratDown c.sn c.sd) ≤ D := by
    rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; dsimp [D]; linarith only [hs_lo]
  have hD_hi : D ≤ fpReal (12 * fpScale + 44 * ratUp c.sn c.sd) := by
    rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; dsimp [D]; linarith only [hs_hi]
  have h_v : (v ^ 640) ^ 2 < (z / 3 * etaOpt1 * (640 / D)) * (v ^ 640) + (z / 3) ^ 2 * etaOpt1 * bOpt1 := by
    have hlo : fpReal (fpowDown (ratDown c.vn c.vd) 640) ≤ v ^ 640 := fpReal_fpowDown_le hv.le hv_lo
    have hhi : v ^ 640 ≤ fpReal (fpowUp (ratUp c.vn c.vd) 640) := le_fpReal_fpowUp hv.le hv_hi (by decide)
    have hsq : (v ^ 640) ^ 2 ≤ fpReal (fmulUp (fpowUp (ratUp c.vn c.vd) 640) (fpowUp (ratUp c.vn c.vd) 640)) := by
      rw [sq]; exact le_trans (mul_le_mul hhi hhi (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have h640D : fpReal (fdivDown (640 * fpScale) (12 * fpScale + 44 * ratUp c.sn c.sd)) ≤ 640 / D := by
      calc fpReal (fdivDown (640 * fpScale) (12 * fpScale + 44 * ratUp c.sn c.sd))
          ≤ fpReal (640 * fpScale) / fpReal (12 * fpScale + 44 * ratUp c.sn c.sd) := fpReal_fdivDown_le hD_hi_pos
        _ = 640 / fpReal (12 * fpScale + 44 * ratUp c.sn c.sd) := by rw [fpReal_natMul, fpReal_one]; norm_num
        _ ≤ 640 / D := div_le_div_of_nonneg_left (by norm_num) hD_pos hD_hi
    have ha : fpReal (fmulDown (fmulDown beta_lo etaLo)
        (fdivDown (640 * fpScale) (12 * fpScale + 44 * ratUp c.sn c.sd))) ≤ z / 3 * etaOpt1 * (640 / D) :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbe_lo h640D (fpReal_nonneg _) (by positivity))
    have hlt := fpReal_strictMono hok_v
    rw [fpReal_add] at hlt
    have hmul : fpReal (fmulDown (fmulDown (fmulDown beta_lo etaLo)
        (fdivDown (640 * fpScale) (12 * fpScale + 44 * ratUp c.sn c.sd)))
        (fpowDown (ratDown c.vn c.vd) 640)) ≤ (z / 3 * etaOpt1 * (640 / D)) * v ^ 640 :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul ha hlo (fpReal_nonneg _) (by positivity))
    linarith only [hsq, hlt, hmul, hc_lo]
  set N : ℝ := 48 + 2 * D * v
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set N_lo := 48 * fpScale + 2 * fmulDown (12 * fpScale + 44 * ratDown c.sn c.sd) (ratDown c.vn c.vd)
  set N_hi := 48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp c.sn c.sd) (ratUp c.vn c.vd)
  have hN_lo : fpReal N_lo ≤ N := by
    have hDv : fpReal (fmulDown (12 * fpScale + 44 * ratDown c.sn c.sd) (ratDown c.vn c.vd)) ≤ D * v :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hD_lo hv_lo (fpReal_nonneg _) hD_pos.le)
    dsimp [N_lo, N]; rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; linarith only [hDv]
  have hN_hi : N ≤ fpReal N_hi := by
    have hDv : D * v ≤ fpReal (fmulUp (12 * fpScale + 44 * ratUp c.sn c.sd) (ratUp c.vn c.vd)) :=
      le_trans (mul_le_mul hD_hi hv_hi hv.le (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    dsimp [N_hi, N]; rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; linarith only [hDv]
  set x : ℝ := (4 + 4 * z) / N
  set x_lo := fdivDown (4 * fpScale + 4 * ratDown c.zn c.zd) N_hi
  set x_hi := fdivUp (4 * fpScale + 4 * ratUp c.zn c.zd) N_lo
  have hx_lo : fpReal x_lo ≤ x := by
    have hnum : fpReal (4 * fpScale + 4 * ratDown c.zn c.zd) ≤ 4 + 4 * z := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; linarith only [hz_lo]
    calc fpReal x_lo ≤ fpReal (4 * fpScale + 4 * ratDown c.zn c.zd) / fpReal N_hi := fpReal_fdivDown_le hN_hi_pos
      _ ≤ (4 + 4 * z) / fpReal N_hi := div_le_div_of_nonneg_right hnum (fpReal_nonneg _)
      _ ≤ (4 + 4 * z) / N := div_le_div_of_nonneg_left (by linarith only [hz]) hN_pos hN_hi
  have hx_hi : x ≤ fpReal x_hi := by
    have hnum : 4 + 4 * z ≤ fpReal (4 * fpScale + 4 * ratUp c.zn c.zd) := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul, fpReal_one]; norm_num; linarith only [hz_hi]
    have hNlo_posR : (0 : ℝ) < fpReal N_lo := div_pos (Nat.cast_pos.2 hN_lo_pos) fpScale_pos
    calc x = (4 + 4 * z) / N := rfl
      _ ≤ (4 + 4 * z) / fpReal N_lo := div_le_div_of_nonneg_left (by linarith only [hz]) hNlo_posR hN_lo
      _ ≤ fpReal (4 * fpScale + 4 * ratUp c.zn c.zd) / fpReal N_lo := div_le_div_of_nonneg_right hnum hNlo_posR.le
      _ ≤ fpReal x_hi := le_fpReal_fdivUp hN_lo_pos
  have hy_lo : fpReal (ratDown 1 16) ≤ (1 / 16 : ℝ) := by
    simpa using fpReal_ratDown_le (num := 1) (den := 16) (by decide)
  have hy_hi : (1 / 16 : ℝ) ≤ fpReal (ratUp 1 16) := by
    simpa using le_fpReal_ratUp (num := 1) (den := 16) (by decide)
  have h_1 : (p ^ 137 * q ^ 6) ^ 2 <
      (z / 3 * etaOpt1 * (137 * x + 6 * (1 / 16 : ℝ))) * (p ^ 137 * q ^ 6) + (z / 3) ^ 2 * etaOpt1 * bOpt1 := by
    have hlo : fpReal (fmulDown (fpowDown (ratDown c.pn c.pd) 137) (fpowDown (ratDown c.qn c.qd) 6)) ≤ p ^ 137 * q ^ 6 :=
      le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul (fpReal_fpowDown_le hp.le hp_lo) (fpReal_fpowDown_le hq.le hq_lo) (fpReal_nonneg _) (by positivity))
    have hhi : p ^ 137 * q ^ 6 ≤ fpReal (fmulUp (fpowUp (ratUp c.pn c.pd) 137) (fpowUp (ratUp c.qn c.qd) 6)) :=
      le_trans (mul_le_mul (le_fpReal_fpowUp hp.le hp_hi (by decide))
        (le_fpReal_fpowUp hq.le hq_hi (by decide)) (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have hsq : (p ^ 137 * q ^ 6) ^ 2 ≤
        fpReal (fmulUp (fmulUp (fpowUp (ratUp c.pn c.pd) 137) (fpowUp (ratUp c.qn c.qd) 6))
                       (fmulUp (fpowUp (ratUp c.pn c.pd) 137) (fpowUp (ratUp c.qn c.qd) 6))) := by
      rw [sq]; exact le_trans (mul_le_mul hhi hhi (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have hlin : fpReal (137 * x_lo + 6 * ratDown 1 16) ≤ 137 * x + 6 * (1 / 16 : ℝ) := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul]; norm_num; linarith only [hx_lo, hy_lo]
    have ha : fpReal (fmulDown (fmulDown beta_lo etaLo) (137 * x_lo + 6 * ratDown 1 16)) ≤
        z / 3 * etaOpt1 * (137 * x + 6 * (1 / 16 : ℝ)) :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbe_lo hlin (fpReal_nonneg _) (by positivity))
    have hlt := fpReal_strictMono hok_1
    rw [fpReal_add] at hlt
    have hmul : fpReal (fmulDown (fmulDown (fmulDown beta_lo etaLo) (137 * x_lo + 6 * ratDown 1 16))
        (fmulDown (fpowDown (ratDown c.pn c.pd) 137) (fpowDown (ratDown c.qn c.qd) 6))) ≤
        (z / 3 * etaOpt1 * (137 * x + 6 * (1 / 16 : ℝ))) * (p ^ 137 * q ^ 6) :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul ha hlo (fpReal_nonneg _) (by positivity))
    linarith only [hsq, hlt, hmul, hc_lo]
  set U0 : ℝ := z / 3 * etaOpt1 * (3 * x + 180 * (1 / 16 : ℝ))
  have hx_pos : 0 < x := div_pos (by linarith only [hz]) hN_pos
  have hU0_pos : 0 < U0 := by dsimp [U0]; positivity
  set R0 : ℝ := z / 3 * bOpt1 / U0
  have hB_nn : 0 ≤ bOpt1 := by unfold bOpt1; positivity
  have hR0_nn : 0 ≤ R0 := div_nonneg (mul_nonneg (by positivity) hB_nn) hU0_pos.le
  set U0_lo := fmulDown (fmulDown beta_lo etaLo) (3 * x_lo + 180 * ratDown 1 16)
  set U0_hi := fmulUp (fmulUp beta_hi etaHi) (3 * x_hi + 180 * ratUp 1 16)
  have hU0_lo : fpReal U0_lo ≤ U0 := by
    have hlin : fpReal (3 * x_lo + 180 * ratDown 1 16) ≤ 3 * x + 180 * (1 / 16 : ℝ) := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul]; norm_num; linarith only [hx_lo, hy_lo]
    exact le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbe_lo hlin (fpReal_nonneg _) (by positivity))
  have hU0_hi : U0 ≤ fpReal U0_hi := by
    have hlin : 3 * x + 180 * (1 / 16 : ℝ) ≤ fpReal (3 * x_hi + 180 * ratUp 1 16) := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul]; norm_num; linarith only [hx_hi, hy_hi]
    exact le_trans (mul_le_mul hbe_hi hlin (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  set U03_lo := fmulDown (fmulDown U0_lo U0_lo) U0_lo
  set U03_hi := fmulUp (fmulUp U0_hi U0_hi) U0_hi
  have hU03_lo : fpReal U03_lo ≤ U0 ^ 3 := by
    have h2 : fpReal (fmulDown U0_lo U0_lo) ≤ U0 * U0 :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hU0_lo hU0_lo (fpReal_nonneg _) hU0_pos.le)
    have h3 : fpReal U03_lo ≤ (U0 * U0) * U0 :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul h2 hU0_lo (fpReal_nonneg _) (by positivity))
    simpa [pow_succ] using h3
  have hU03_hi : U0 ^ 3 ≤ fpReal U03_hi := by
    have h2 : U0 * U0 ≤ fpReal (fmulUp U0_hi U0_hi) :=
      le_trans (mul_le_mul hU0_hi hU0_hi hU0_pos.le (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have h3 : (U0 * U0) * U0 ≤ fpReal U03_hi :=
      le_trans (mul_le_mul h2 hU0_hi hU0_pos.le (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    simpa [pow_succ] using h3
  have h_2 : ((p ^ 9 * q ^ 718) / U0 ^ 3) ^ 2 <
      (z / 3 * etaOpt1 * (3 * R0 + 178 * (1 / 16 : ℝ))) * ((p ^ 9 * q ^ 718) / U0 ^ 3) +
      (z / 3) ^ 2 * etaOpt1 * bOpt1 := by
    have hnum_lo : fpReal (fmulDown (fpowDown (ratDown c.pn c.pd) 9) (fpowDown (ratDown c.qn c.qd) 718)) ≤
        p ^ 9 * q ^ 718 :=
      le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul (fpReal_fpowDown_le hp.le hp_lo) (fpReal_fpowDown_le hq.le hq_lo) (fpReal_nonneg _) (by positivity))
    have hnum_hi : p ^ 9 * q ^ 718 ≤
        fpReal (fmulUp (fpowUp (ratUp c.pn c.pd) 9) (fpowUp (ratUp c.qn c.qd) 718)) :=
      le_trans (mul_le_mul (le_fpReal_fpowUp hp.le hp_hi (by decide))
        (le_fpReal_fpowUp hq.le hq_hi (by decide)) (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have hlo : fpReal (fdivDown (fmulDown (fpowDown (ratDown c.pn c.pd) 9) (fpowDown (ratDown c.qn c.qd) 718)) U03_hi) ≤
        (p ^ 9 * q ^ 718) / U0 ^ 3 := by
      calc fpReal (fdivDown _ U03_hi)
          ≤ fpReal (fmulDown (fpowDown (ratDown c.pn c.pd) 9) (fpowDown (ratDown c.qn c.qd) 718)) / fpReal U03_hi :=
            fpReal_fdivDown_le hU03_hi_pos
        _ ≤ (p ^ 9 * q ^ 718) / fpReal U03_hi := div_le_div_of_nonneg_right hnum_lo (fpReal_nonneg _)
        _ ≤ (p ^ 9 * q ^ 718) / U0 ^ 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hU03_hi
    have hhi : (p ^ 9 * q ^ 718) / U0 ^ 3 ≤
        fpReal (fdivUp (fmulUp (fpowUp (ratUp c.pn c.pd) 9) (fpowUp (ratUp c.qn c.qd) 718)) U03_lo) := by
      have hU03lo_posR : (0 : ℝ) < fpReal U03_lo := div_pos (Nat.cast_pos.2 hU03_lo_pos) fpScale_pos
      calc (p ^ 9 * q ^ 718) / U0 ^ 3
          ≤ (p ^ 9 * q ^ 718) / fpReal U03_lo := div_le_div_of_nonneg_left (by positivity) hU03lo_posR hU03_lo
        _ ≤ fpReal (fmulUp (fpowUp (ratUp c.pn c.pd) 9) (fpowUp (ratUp c.qn c.qd) 718)) / fpReal U03_lo :=
            div_le_div_of_nonneg_right hnum_hi hU03lo_posR.le
        _ ≤ fpReal (fdivUp _ U03_lo) := le_fpReal_fdivUp hU03_lo_pos
    have hsq : ((p ^ 9 * q ^ 718) / U0 ^ 3) ^ 2 ≤
        fpReal (fmulUp (fdivUp (fmulUp (fpowUp (ratUp c.pn c.pd) 9) (fpowUp (ratUp c.qn c.qd) 718)) U03_lo)
                       (fdivUp (fmulUp (fpowUp (ratUp c.pn c.pd) 9) (fpowUp (ratUp c.qn c.qd) 718)) U03_lo)) := by
      rw [sq]; exact le_trans (mul_le_mul hhi hhi (by positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
    have hR0_lo : fpReal (fdivDown (fmulDown beta_lo bLo) U0_hi) ≤ R0 := by
      have hnum : fpReal (fmulDown beta_lo bLo) ≤ z / 3 * bOpt1 :=
        le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbeta_lo fpReal_bLo_le (fpReal_nonneg _) (by positivity))
      calc fpReal (fdivDown (fmulDown beta_lo bLo) U0_hi)
          ≤ fpReal (fmulDown beta_lo bLo) / fpReal U0_hi := fpReal_fdivDown_le hU0_hi_pos
        _ ≤ (z / 3 * bOpt1) / fpReal U0_hi := div_le_div_of_nonneg_right hnum (fpReal_nonneg _)
        _ ≤ R0 := div_le_div_of_nonneg_left (mul_nonneg (by positivity) hB_nn) hU0_pos hU0_hi
    have hlin : fpReal (3 * fdivDown (fmulDown beta_lo bLo) U0_hi + 178 * ratDown 1 16) ≤
        3 * R0 + 178 * (1 / 16 : ℝ) := by
      rw [fpReal_add, fpReal_natMul, fpReal_natMul]; norm_num; linarith only [hR0_lo, hy_lo]
    have ha : fpReal (fmulDown (fmulDown beta_lo etaLo)
        (3 * fdivDown (fmulDown beta_lo bLo) U0_hi + 178 * ratDown 1 16)) ≤
        z / 3 * etaOpt1 * (3 * R0 + 178 * (1 / 16 : ℝ)) :=
      le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hbe_lo hlin (fpReal_nonneg _) (by positivity))
    have hlt := fpReal_strictMono hok_2
    rw [fpReal_add] at hlt
    have hmul : fpReal (fmulDown (fmulDown (fmulDown beta_lo etaLo)
        (3 * fdivDown (fmulDown beta_lo bLo) U0_hi + 178 * ratDown 1 16))
        (fdivDown (fmulDown (fpowDown (ratDown c.pn c.pd) 9) (fpowDown (ratDown c.qn c.qd) 718)) U03_hi)) ≤
        (z / 3 * etaOpt1 * (3 * R0 + 178 * (1 / 16 : ℝ))) * ((p ^ 9 * q ^ 718) / U0 ^ 3) :=
      le_trans (fpReal_fmulDown_le _ _)
        (mul_le_mul ha hlo (fpReal_nonneg _) (mul_nonneg (by positivity) (by linarith only [hR0_nn])))
    linarith only [hsq, hlt, hmul, hc_lo]
  rcases filling_on_cone hz hzlt hs hv hp hq h_s h_v h_1 h_2 with ⟨c_fill, hc_fill, hfill⟩
  refine ⟨c_fill, hc_fill, mul_pos hN_pos hp, by linarith only [hq], ?_, ?_, ?_, ?_, hfill⟩
  · exact le_trans (fpReal_fmulDown_le _ _) (mul_le_mul hN_lo hp_lo (fpReal_nonneg _) hN_pos.le)
  · exact le_trans (mul_le_mul hN_hi hp_hi hp.le (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  · rw [fpReal_natMul]; norm_num; linarith only [hq_lo]
  · rw [fpReal_natMul]; norm_num; linarith only [hq_hi]

/-- **Master Soundness Theorem for One Bootstrap Step**:
if `checkBootstrapStep c = true` and `(c.zn / c.zd : ℝ) < capSetConstant`, then
`(c.tn / c.td : ℝ) ≤ capSetConstant`! -/
theorem bootstrapStep_sound (c : StepCert) (hchk : checkBootstrapStep c = true)
    (hzlt : (c.zn : ℝ) / (c.zd : ℝ) < capSetConstant) :
    (c.tn : ℝ) / (c.td : ℝ) ≤ capSetConstant := by
  have hchk0 := hchk
  unfold checkBootstrapStep at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hv00⟩, hv01⟩, hvm0⟩, hvm1⟩, hvp0⟩, hvp1⟩, htn⟩, htd⟩,
    _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, _⟩⟩, ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩⟩, hKspec⟩
  rcases bootstrapStep_cone_filling c hchk0 hzlt
    with ⟨c_fill, hc_fill, hX, hY, hXl, hXh, hYl, hYh, hfill⟩
  have hXm_hi := le_trans (mul_le_mul hXh le_fpReal_tm718Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hYm_hi := le_trans (mul_le_mul hYh le_fpReal_tp9Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hXp_hi := le_trans (mul_le_mul hXh le_fpReal_tp6Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  have hYp_hi := le_trans (mul_le_mul hYh le_fpReal_tm137Up (by unfold tTilt; positivity) (fpReal_nonneg _)) (le_fpReal_fmulUp _ _)
  exact checkKSpec_sound c _ _ _ _ _ hv00 hv01 hvm0 hvm1 hvp0 hvp1 htn htd hX hY hc_fill hfill hKspec
    (K0_1d_incl_excl_le_K_exact hX.le hY.le hXl hXh hYl hYh)
    (K_exact_div_le_unwindowedUp (by unfold tTilt; positivity) (by unfold tTilt; positivity) hXm_hi hYm_hi)
    (K_exact_div_le_unwindowedUp (by unfold tTilt; positivity) (by unfold tTilt; positivity) hXp_hi hYp_hi)

end
end C4aCapSet
