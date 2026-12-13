module

public import CapSetLowerBound.ParaboloidAndFP64

/-!
# Walk Weight Factorization, Fixed-Point Step Matrices, and Score-Grouped Transitions

Normalizes the 28-step walk weight by `cScale ^ 1000`, builds sound 64-bit fixed-point step weights
(`rowWt0Down..rowWt27Up`), aggregates transitions (`buildMat2N`, `buildTrans`), and establishes the
left/right transition evaluation identities (`evalTrLeft_buildTrans`, `evalTrRight_buildTrans`).
-/

@[expose] public section

namespace C4aCapSet

section
/-! ## Section 1: Universal Constant Enclosures and 28-Step Walk Factorization -/

/-- Scaling base `c = 223 / 100 = 2.23` (`c^1000` normalizes `K_exact` to `O(1)`). -/
noncomputable def cScale : ℝ := 223 / 100

/-- Tilt ratio `t = 2001 / 2000` for Chernoff cone tails (`Km`, `Kp`). -/
noncomputable def tTilt : ℝ := 2001 / 2000

lemma cScale_pos : (0 : ℝ) < cScale := by unfold cScale; norm_num
lemma tTilt_gt_one : (1 : ℝ) < tTilt := by unfold tTilt; norm_num

/-- Fixed-point enclosures of universal constants (`1/c`, `1/c^7`, `t`, `1/t`, `etaOpt1`, `bOpt1`). -/
def cInvLo : Nat := ratDown 100 223
def cInvHi : Nat := ratUp 100 223
def c7InvLo : Nat := fpowDown cInvLo 7
def c7InvHi : Nat := fpowUp cInvHi 7
def etaLo : Nat := ratDown 313456390457 1000000000000
def etaHi : Nat := ratUp 313456390457 1000000000000
def bLo : Nat := ratDown 320731 1000000
def bHi : Nat := ratUp 320731 1000000
def tHi : Nat := ratUp 2001 2000
def tInvHi : Nat := ratUp 2000 2001
def tm718Up : Nat := fpowUp tInvHi 718
def tp9Up : Nat := fpowUp tHi 9
def tp6Up : Nat := fpowUp tHi 6
def tm137Up : Nat := fpowUp tInvHi 137

lemma fpReal_cInvLo_le : fpReal cInvLo ≤ 1 / cScale := by
  have h := fpReal_ratDown_le (num := 100) (den := 223) (by decide)
  unfold cInvLo cScale; norm_num at h ⊢; linarith

lemma le_fpReal_cInvHi : 1 / cScale ≤ fpReal cInvHi := by
  have h := le_fpReal_ratUp (num := 100) (den := 223) (by decide)
  unfold cInvHi cScale; norm_num at h ⊢; linarith

lemma fpReal_c7InvLo_le : fpReal c7InvLo ≤ (1 / cScale) ^ 7 := by
  have hc := cScale_pos
  exact fpReal_fpowDown_le (by positivity) fpReal_cInvLo_le

lemma le_fpReal_c7InvHi : (1 / cScale) ^ 7 ≤ fpReal c7InvHi := by
  have hc := cScale_pos
  exact le_fpReal_fpowUp (by positivity) le_fpReal_cInvHi (by decide)

lemma fpReal_etaLo_le : fpReal etaLo ≤ etaOpt1 := by
  have h := fpReal_ratDown_le (num := 313456390457) (den := 1000000000000) (by decide)
  unfold etaLo etaOpt1; exact_mod_cast h

lemma le_fpReal_etaHi : etaOpt1 ≤ fpReal etaHi := by
  have h := le_fpReal_ratUp (num := 313456390457) (den := 1000000000000) (by decide)
  unfold etaHi etaOpt1; exact_mod_cast h

lemma fpReal_bLo_le : fpReal bLo ≤ bOpt1 := by
  have h := fpReal_ratDown_le (num := 320731) (den := 1000000) (by decide)
  unfold bLo bOpt1; exact_mod_cast h

lemma le_fpReal_bHi : bOpt1 ≤ fpReal bHi := by
  have h := le_fpReal_ratUp (num := 320731) (den := 1000000) (by decide)
  unfold bHi bOpt1; exact_mod_cast h

private lemma tTilt_le_tHi : tTilt ≤ fpReal tHi := by
  have h := le_fpReal_ratUp (num := 2001) (den := 2000) (by decide)
  unfold tHi tTilt; norm_num at h ⊢; linarith

private lemma tTilt_inv_le_tInvHi : tTilt⁻¹ ≤ fpReal tInvHi := by
  have h := le_fpReal_ratUp (num := 2000) (den := 2001) (by decide)
  unfold tInvHi tTilt; norm_num at h ⊢; linarith

lemma le_fpReal_tm718Up : tTilt ^ (-718 : ℤ) ≤ fpReal tm718Up := by
  rw [show tTilt ^ (-718 : ℤ) = (tTilt⁻¹) ^ (718 : ℕ) by rw [zpow_neg, inv_pow]; rfl]
  exact le_fpReal_fpowUp (by unfold tTilt; positivity) tTilt_inv_le_tInvHi (by decide)

lemma le_fpReal_tp9Up : tTilt ^ (9 : ℤ) ≤ fpReal tp9Up :=
  le_fpReal_fpowUp (by unfold tTilt; positivity) tTilt_le_tHi (by decide)

lemma le_fpReal_tp6Up : tTilt ^ (6 : ℤ) ≤ fpReal tp6Up :=
  le_fpReal_fpowUp (by unfold tTilt; positivity) tTilt_le_tHi (by decide)

lemma le_fpReal_tm137Up : tTilt ^ (-137 : ℤ) ≤ fpReal tm137Up := by
  rw [show tTilt ^ (-137 : ℤ) = (tTilt⁻¹) ^ (137 : ℕ) by rw [zpow_neg, inv_pow]; rfl]
  exact le_fpReal_fpowUp (by unfold tTilt; positivity) tTilt_inv_le_tInvHi (by decide)

/-- Boolean encodings of row output color, embedded color, source port, and target port. -/
def rowOutColor (i : Fin 27) : Bool := !(getBit (rowVal i) 4 == 1)
def rowEmbColor (i : Fin 27) : Bool := getBit (rowVal i) 5 == 1
def rowSrcBool (isB : Bool) (i : Fin 27) : Bool := srcPort isB (rowVal i) == 1
def rowTgtBool (isB : Bool) (i : Fin 27) : Bool := tgtPort isB (rowVal i) == 1

lemma getBit_lt_two (r d : Nat) : getBit r d < 2 := by
  unfold getBit; rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)

lemma srcPort_lt_two (isB : Bool) (r : Nat) : srcPort isB r < 2 := by
  unfold srcPort; split_ifs <;> exact getBit_lt_two _ _

lemma tgtPort_lt_two (isB : Bool) (r : Nat) : tgtPort isB r < 2 := by
  unfold tgtPort; split_ifs <;> have := getBit_lt_two r 0 <;> have := getBit_lt_two r 1 <;> omega

lemma port_eq_iff_bool {a b : Nat} (ha : a < 2) (hb : b < 2) :
    a = b ↔ (a == 1) = (b == 1) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

lemma isClosedWalk_iff_bool (w : Fin 28 → Fin 27) :
    isClosedWalk w ↔
      ∀ t : Fin 28, rowTgtBool (isLayoutB t) (w t) =
        rowSrcBool (isLayoutB (nextStep t)) (w (nextStep t)) := by
  unfold isClosedWalk rowTgtBool rowSrcBool
  refine forall_congr' fun t => port_eq_iff_bool (tgtPort_lt_two _ _) (srcPort_lt_two _ _)

/-- Number of `1`-bits in the 5 seven-dim slot positions `[2, 3, 5, 6, 7]` of row `r`. -/
def rowCount5 (r : Nat) : Nat :=
  getBit r 2 + getBit r 3 + getBit r 5 + getBit r 6 + getBit r 7

/-- Number of `1`-bits in the 4 non-embedded slot positions `[2, 3, 6, 7]` of row `r` (step 27). -/
def rowCount4 (r : Nat) : Nat :=
  getBit r 2 + getBit r 3 + getBit r 6 + getBit r 7

lemma rowCount5_le (r : Nat) : rowCount5 r ≤ 5 := by
  unfold rowCount5
  have := getBit_lt_two r 2; have := getBit_lt_two r 3; have := getBit_lt_two r 5
  have := getBit_lt_two r 6; have := getBit_lt_two r 7; omega

lemma rowCount4_le (r : Nat) : rowCount4 r ≤ 4 := by
  unfold rowCount4
  have := getBit_lt_two r 2; have := getBit_lt_two r 3
  have := getBit_lt_two r 6; have := getBit_lt_two r 7; omega

/-- Exact real scaled weight of a single step `(t, i)` (normalizing `walkWeight` by `cScale^1000`). -/
noncomputable def stepRealWt (X Y : ℝ) (t : Fin 28) (i : Fin 27) : ℝ :=
  let fX := X / cScale ^ 7
  let fY := (64 + Y) / cScale ^ 7
  let fS := if getBit (rowVal i) 4 == 1 then (1 : ℝ) / cScale else (2 : ℝ) / cScale
  if t.1 = 0 then
    fX ^ (rowCount5 (rowVal i)) * fY ^ (5 - rowCount5 (rowVal i))
  else if t.1 = 27 then
    fX ^ (rowCount4 (rowVal i)) * fY ^ (4 - rowCount4 (rowVal i)) * fS
  else
    fX ^ (rowCount5 (rowVal i)) * fY ^ (5 - rowCount5 (rowVal i)) * fS

lemma stepRealWt_nonneg {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (t : Fin 28) (i : Fin 27) :
    0 ≤ stepRealWt X Y t i := by
  unfold stepRealWt
  have hc := cScale_pos
  split_ifs <;> positivity

/-- Helper: product of 5 binary-choice factors equals `fX^k * fY^(5 - k)`. -/
private lemma prod_five_bits (a b : ℝ) (r : Nat) :
    (if getBit r 2 == 1 then a else b) *
    (if getBit r 3 == 1 then a else b) *
    (if getBit r 5 == 1 then a else b) *
    (if getBit r 6 == 1 then a else b) *
    (if getBit r 7 == 1 then a else b) =
    a ^ (rowCount5 r) * b ^ (5 - rowCount5 r) := by
  unfold rowCount5
  have h2 : getBit r 2 = 0 ∨ getBit r 2 = 1 := by have := getBit_lt_two r 2; omega
  have h3 : getBit r 3 = 0 ∨ getBit r 3 = 1 := by have := getBit_lt_two r 3; omega
  have h5 : getBit r 5 = 0 ∨ getBit r 5 = 1 := by have := getBit_lt_two r 5; omega
  have h6 : getBit r 6 = 0 ∨ getBit r 6 = 1 := by have := getBit_lt_two r 6; omega
  have h7 : getBit r 7 = 0 ∨ getBit r 7 = 1 := by have := getBit_lt_two r 7; omega
  rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> rcases h5 with e5 | e5 <;>
  rcases h6 with e6 | e6 <;> rcases h7 with e7 | e7 <;>
  (simp only [e2, e3, e5, e6, e7, beq_iff_eq, zero_ne_one, ↓reduceIte]; ring)

/-- Helper: product of 4 binary-choice factors equals `fX^k * fY^(4 - k)`. -/
private lemma prod_four_bits (a b : ℝ) (r : Nat) :
    (if getBit r 2 == 1 then a else b) *
    (if getBit r 3 == 1 then a else b) *
    (if getBit r 6 == 1 then a else b) *
    (if getBit r 7 == 1 then a else b) =
    a ^ (rowCount4 r) * b ^ (4 - rowCount4 r) := by
  unfold rowCount4
  have h2 : getBit r 2 = 0 ∨ getBit r 2 = 1 := by have := getBit_lt_two r 2; omega
  have h3 : getBit r 3 = 0 ∨ getBit r 3 = 1 := by have := getBit_lt_two r 3; omega
  have h6 : getBit r 6 = 0 ∨ getBit r 6 = 1 := by have := getBit_lt_two r 6; omega
  have h7 : getBit r 7 = 0 ∨ getBit r 7 = 1 := by have := getBit_lt_two r 7; omega
  rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;>
  rcases h6 with e6 | e6 <;> rcases h7 with e7 | e7 <;>
  (simp only [e2, e3, e6, e7, beq_iff_eq, zero_ne_one, ↓reduceIte]; ring)

/-- Exact factorization: `walkWeight X Y w / cScale^1000 = ∏ t : Fin 28, stepRealWt X Y t (w.1 t)`. -/
lemma walkWeight_div_c1000 (X Y : ℝ) (w : AdmittedWalk) :
    walkWeight X Y w / cScale ^ 1000 = ∏ t : Fin 28, stepRealWt X Y t (w.1 t) := by
  let dStep (t : Fin 28) : Nat := if t.1 = 0 then 35 else if t.1 = 27 then 29 else 36
  have hsumD : ∑ t : Fin 28, dStep t = 1000 := by decide
  have hc1000 : cScale ^ 1000 = ∏ t : Fin 28, cScale ^ (dStep t) := by
    rw [Finset.prod_pow_eq_pow_sum, hsumD]
  unfold walkWeight
  rw [Fintype.prod_prod_type, hc1000, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hcne : cScale ≠ 0 := cScale_pos.ne'
  have hdiv_ite : ∀ (b : Bool),
      (if b = true then X / cScale ^ 7 else (64 + Y) / cScale ^ 7) =
      (if b = true then X else 64 + Y) / cScale ^ 7 := fun b => by cases b <;> rfl
  have hdiv_s : ∀ (b : Bool),
      (if b = true then (1 : ℝ) / cScale else (2 : ℝ) / cScale) =
      (if b = true then (1 : ℝ) else 2) / cScale := fun b => by cases b <;> rfl
  rw [Fin.prod_univ_six]
  unfold posWeight walkWord stepRealWt dStep
  by_cases ht0 : t.1 = 0
  · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
    subst hteq
    have hk0 : posKind (⟨0, by decide⟩, (0 : Fin 6)) = PosKind.slot7 := rfl
    have hk1 : posKind (⟨0, by decide⟩, (1 : Fin 6)) = PosKind.slot7 := rfl
    have hk2 : posKind (⟨0, by decide⟩, (2 : Fin 6)) = PosKind.slot7 := rfl
    have hk3 : posKind (⟨0, by decide⟩, (3 : Fin 6)) = PosKind.slot7 := rfl
    have hk4 : posKind (⟨0, by decide⟩, (4 : Fin 6)) = PosKind.slot7 := rfl
    have hk5 : posKind (⟨0, by decide⟩, (5 : Fin 6)) = PosKind.out := rfl
    have rb0 : realBitPos (0 : Fin 6) = 2 := rfl
    have rb1 : realBitPos (1 : Fin 6) = 3 := rfl
    have rb2 : realBitPos (2 : Fin 6) = 5 := rfl
    have rb3 : realBitPos (3 : Fin 6) = 6 := rfl
    have rb4 : realBitPos (4 : Fin 6) = 7 := rfl
    simp only [hk0, hk1, hk2, hk3, hk4, hk5, rb0, rb1, rb2, rb3, rb4, ↓reduceIte, mul_one]
    rw [← prod_five_bits (X / cScale ^ 7) ((64 + Y) / cScale ^ 7) (rowVal (w.1 ⟨0, by decide⟩))]
    simp only [hdiv_ite]; field_simp [hcne]
  · by_cases ht27 : t.1 = 27
    · have hteq : t = ⟨27, by decide⟩ := Fin.ext ht27
      subst hteq
      have hk0 : posKind (⟨27, by decide⟩, (0 : Fin 6)) = PosKind.slot7 := rfl
      have hk1 : posKind (⟨27, by decide⟩, (1 : Fin 6)) = PosKind.slot7 := rfl
      have hk2 : posKind (⟨27, by decide⟩, (2 : Fin 6)) = PosKind.emb := rfl
      have hk3 : posKind (⟨27, by decide⟩, (3 : Fin 6)) = PosKind.slot7 := rfl
      have hk4 : posKind (⟨27, by decide⟩, (4 : Fin 6)) = PosKind.slot7 := rfl
      have hk5 : posKind (⟨27, by decide⟩, (5 : Fin 6)) = PosKind.scal1 := rfl
      have rb0 : realBitPos (0 : Fin 6) = 2 := rfl
      have rb1 : realBitPos (1 : Fin 6) = 3 := rfl
      have rb3 : realBitPos (3 : Fin 6) = 6 := rfl
      have rb4 : realBitPos (4 : Fin 6) = 7 := rfl
      have rb5 : realBitPos (5 : Fin 6) = 4 := rfl
      simp only [hk0, hk1, hk2, hk3, hk4, hk5, rb0, rb1, rb3, rb4, rb5, show (27 : Nat) ≠ 0 by decide, ↓reduceIte, mul_one]
      rw [← prod_four_bits (X / cScale ^ 7) ((64 + Y) / cScale ^ 7) (rowVal (w.1 ⟨27, by decide⟩))]
      simp only [hdiv_ite, hdiv_s]; field_simp [hcne]
    · have hneO : ∀ j : Fin 6, (t, j) ≠ posOut := fun j h => ht0 (congrArg (fun p : Fin 28 × Fin 6 => p.1.1) h)
      have hneE : ∀ j : Fin 6, (t, j) ≠ posEmb := fun j h => ht27 (congrArg (fun p : Fin 28 × Fin 6 => p.1.1) h)
      have hk0 : posKind (t, (0 : Fin 6)) = PosKind.slot7 := by unfold posKind; simp [hneO, hneE]
      have hk1 : posKind (t, (1 : Fin 6)) = PosKind.slot7 := by unfold posKind; simp [hneO, hneE]
      have hk2 : posKind (t, (2 : Fin 6)) = PosKind.slot7 := by unfold posKind; simp [hneO, hneE]
      have hk3 : posKind (t, (3 : Fin 6)) = PosKind.slot7 := by unfold posKind; simp [hneO, hneE]
      have hk4 : posKind (t, (4 : Fin 6)) = PosKind.slot7 := by unfold posKind; simp [hneO, hneE]
      have hk5 : posKind (t, (5 : Fin 6)) = PosKind.scal1 := by unfold posKind; simp [hneO, hneE]
      have rb0 : realBitPos (0 : Fin 6) = 2 := rfl
      have rb1 : realBitPos (1 : Fin 6) = 3 := rfl
      have rb2 : realBitPos (2 : Fin 6) = 5 := rfl
      have rb3 : realBitPos (3 : Fin 6) = 6 := rfl
      have rb4 : realBitPos (4 : Fin 6) = 7 := rfl
      have rb5 : realBitPos (5 : Fin 6) = 4 := rfl
      simp only [hk0, hk1, hk2, hk3, hk4, hk5, rb0, rb1, rb2, rb3, rb4, rb5, ht0, ht27, ↓reduceIte]
      rw [← prod_five_bits (X / cScale ^ 7) ((64 + Y) / cScale ^ 7) (rowVal (w.1 t))]
      simp only [hdiv_ite, hdiv_s]; field_simp [hcne]

/-! ## Section 2: Fixed-Point Step Weight Enclosures & Transition Builders -/

/-- Fixed-point lower-bound step weights (`t = 0`, `1 ≤ t ≤ 26`, `t = 27`). -/
def rowWt0Down (X_lo Y_lo : Nat) (i : Fin 27) : Nat :=
  let fX := fmulDown X_lo c7InvLo
  let fY := fmulDown (64 * fpScale + Y_lo) c7InvLo
  let k := rowCount5 (rowVal i)
  fmulDown (fpowDown fX k) (fpowDown fY (5 - k))

def rowWtMidDown (X_lo Y_lo : Nat) (i : Fin 27) : Nat :=
  let fX := fmulDown X_lo c7InvLo
  let fY := fmulDown (64 * fpScale + Y_lo) c7InvLo
  let fS := if getBit (rowVal i) 4 == 1 then cInvLo else 2 * cInvLo
  let k := rowCount5 (rowVal i)
  fmulDown (fmulDown (fpowDown fX k) (fpowDown fY (5 - k))) fS

def rowWt27Down (X_lo Y_lo : Nat) (i : Fin 27) : Nat :=
  let fX := fmulDown X_lo c7InvLo
  let fY := fmulDown (64 * fpScale + Y_lo) c7InvLo
  let fS := if getBit (rowVal i) 4 == 1 then cInvLo else 2 * cInvLo
  let k := rowCount4 (rowVal i)
  fmulDown (fmulDown (fpowDown fX k) (fpowDown fY (4 - k))) fS

/-- Fixed-point upper-bound step weights (`t = 0`, `1 ≤ t ≤ 26`, `t = 27`). -/
def rowWt0Up (X_hi Y_hi : Nat) (i : Fin 27) : Nat :=
  let fX := fmulUp X_hi c7InvHi
  let fY := fmulUp (64 * fpScale + Y_hi) c7InvHi
  let k := rowCount5 (rowVal i)
  fmulUp (fpowUp fX k) (fpowUp fY (5 - k))

def rowWtMidUp (X_hi Y_hi : Nat) (i : Fin 27) : Nat :=
  let fX := fmulUp X_hi c7InvHi
  let fY := fmulUp (64 * fpScale + Y_hi) c7InvHi
  let fS := if getBit (rowVal i) 4 == 1 then cInvHi else 2 * cInvHi
  let k := rowCount5 (rowVal i)
  fmulUp (fmulUp (fpowUp fX k) (fpowUp fY (5 - k))) fS

def rowWt27Up (X_hi Y_hi : Nat) (i : Fin 27) : Nat :=
  let fX := fmulUp X_hi c7InvHi
  let fY := fmulUp (64 * fpScale + Y_hi) c7InvHi
  let fS := if getBit (rowVal i) 4 == 1 then cInvHi else 2 * cInvHi
  let k := rowCount4 (rowVal i)
  fmulUp (fmulUp (fpowUp fX k) (fpowUp fY (4 - k))) fS

private lemma hfX_down_le {X : ℝ} {X_lo : Nat} (hX : 0 ≤ X) (hXl : fpReal X_lo ≤ X) :
    fpReal (fmulDown X_lo c7InvLo) ≤ X / cScale ^ 7 := by
  have hc := cScale_pos
  calc fpReal (fmulDown X_lo c7InvLo) ≤ fpReal X_lo * fpReal c7InvLo := fpReal_fmulDown_le _ _
    _ ≤ X * (1 / cScale) ^ 7 := mul_le_mul hXl fpReal_c7InvLo_le (fpReal_nonneg _) hX
    _ = X / cScale ^ 7 := by rw [one_div, inv_pow, div_eq_mul_inv]

private lemma hfY_down_le {Y : ℝ} {Y_lo : Nat} (hY : 0 ≤ Y) (hYl : fpReal Y_lo ≤ Y) :
    fpReal (fmulDown (64 * fpScale + Y_lo) c7InvLo) ≤ (64 + Y) / cScale ^ 7 := by
  have hc := cScale_pos
  have h64 : fpReal (64 * fpScale + Y_lo) ≤ 64 + Y := by
    rw [fpReal_add, fpReal_natMul, fpReal_one]; norm_num; linarith
  calc fpReal (fmulDown (64 * fpScale + Y_lo) c7InvLo)
      ≤ fpReal (64 * fpScale + Y_lo) * fpReal c7InvLo := fpReal_fmulDown_le _ _
    _ ≤ (64 + Y) * (1 / cScale) ^ 7 := mul_le_mul h64 fpReal_c7InvLo_le (fpReal_nonneg _) (by linarith)
    _ = (64 + Y) / cScale ^ 7 := by rw [one_div, inv_pow, div_eq_mul_inv]

private lemma hfS_down_le (i : Fin 27) :
    fpReal (if getBit (rowVal i) 4 == 1 then cInvLo else 2 * cInvLo) ≤
      (if getBit (rowVal i) 4 == 1 then (1 : ℝ) / cScale else (2 : ℝ) / cScale) := by
  split_ifs
  · exact fpReal_cInvLo_le
  · rw [fpReal_natMul]; push_cast
    linarith [fpReal_cInvLo_le, show (2 : ℝ) * (1 / cScale) = 2 / cScale by ring]

private lemma le_hfX_up {X : ℝ} {X_hi : Nat} (_hX : 0 ≤ X) (hXh : X ≤ fpReal X_hi) :
    X / cScale ^ 7 ≤ fpReal (fmulUp X_hi c7InvHi) := by
  have hc := cScale_pos
  calc X / cScale ^ 7 = X * (1 / cScale) ^ 7 := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ fpReal X_hi * fpReal c7InvHi := mul_le_mul hXh le_fpReal_c7InvHi (by positivity) (fpReal_nonneg _)
    _ ≤ fpReal (fmulUp X_hi c7InvHi) := le_fpReal_fmulUp _ _

private lemma le_hfY_up {Y : ℝ} {Y_hi : Nat} (_hY : 0 ≤ Y) (hYh : Y ≤ fpReal Y_hi) :
    (64 + Y) / cScale ^ 7 ≤ fpReal (fmulUp (64 * fpScale + Y_hi) c7InvHi) := by
  have hc := cScale_pos
  have h64 : 64 + Y ≤ fpReal (64 * fpScale + Y_hi) := by
    rw [fpReal_add, fpReal_natMul, fpReal_one]; norm_num; linarith
  calc (64 + Y) / cScale ^ 7 = (64 + Y) * (1 / cScale) ^ 7 := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ fpReal (64 * fpScale + Y_hi) * fpReal c7InvHi :=
        mul_le_mul h64 le_fpReal_c7InvHi (by positivity) (fpReal_nonneg _)
    _ ≤ fpReal (fmulUp (64 * fpScale + Y_hi) c7InvHi) := le_fpReal_fmulUp _ _

private lemma le_hfS_up (i : Fin 27) :
    (if getBit (rowVal i) 4 == 1 then (1 : ℝ) / cScale else (2 : ℝ) / cScale) ≤
      fpReal (if getBit (rowVal i) 4 == 1 then cInvHi else 2 * cInvHi) := by
  split_ifs
  · exact le_fpReal_cInvHi
  · rw [fpReal_natMul]; push_cast
    linarith [le_fpReal_cInvHi, show (2 : ℝ) * (1 / cScale) = 2 / cScale by ring]

private lemma prod_pow_down_le {X Y : ℝ} {X_lo Y_lo : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXl : fpReal X_lo ≤ X) (hYl : fpReal Y_lo ≤ Y) (k m : Nat) :
    fpReal (fmulDown (fpowDown (fmulDown X_lo c7InvLo) k)
      (fpowDown (fmulDown (64 * fpScale + Y_lo) c7InvLo) m)) ≤
      (X / cScale ^ 7) ^ k * ((64 + Y) / cScale ^ 7) ^ m := by
  have hc := cScale_pos
  exact le_trans (fpReal_fmulDown_le _ _)
    (mul_le_mul (fpReal_fpowDown_le (by positivity) (hfX_down_le hX hXl))
      (fpReal_fpowDown_le (by positivity) (hfY_down_le hY hYl))
      (fpReal_nonneg _) (by positivity))

private lemma le_prod_pow_up {X Y : ℝ} {X_hi Y_hi : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXh : X ≤ fpReal X_hi) (hYh : Y ≤ fpReal Y_hi) {k m : Nat} (hk : k < 2048) (hm : m < 2048) :
    (X / cScale ^ 7) ^ k * ((64 + Y) / cScale ^ 7) ^ m ≤
      fpReal (fmulUp (fpowUp (fmulUp X_hi c7InvHi) k)
        (fpowUp (fmulUp (64 * fpScale + Y_hi) c7InvHi) m)) := by
  have hc := cScale_pos
  exact le_trans
    (mul_le_mul (le_fpReal_fpowUp (by positivity) (le_hfX_up hX hXh) hk)
      (le_fpReal_fpowUp (by positivity) (le_hfY_up hY hYh) hm)
      (by positivity) (fpReal_nonneg _))
    (le_fpReal_fmulUp _ _)

lemma rowWt0Down_le {X Y : ℝ} {X_lo Y_lo : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXl : fpReal X_lo ≤ X) (hYl : fpReal Y_lo ≤ Y) (i : Fin 27) :
    fpReal (rowWt0Down X_lo Y_lo i) ≤ stepRealWt X Y ⟨0, by omega⟩ i := by
  unfold rowWt0Down stepRealWt; simp only [↓reduceIte]
  exact prod_pow_down_le hX hY hXl hYl _ _

lemma rowWtMidDown_le {X Y : ℝ} {X_lo Y_lo : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXl : fpReal X_lo ≤ X) (hYl : fpReal Y_lo ≤ Y)
    (t : Fin 28) (ht0 : t.1 ≠ 0) (ht27 : t.1 ≠ 27) (i : Fin 27) :
    fpReal (rowWtMidDown X_lo Y_lo i) ≤ stepRealWt X Y t i := by
  unfold rowWtMidDown stepRealWt; simp only [ht0, ht27, ↓reduceIte]
  have hc := cScale_pos
  exact le_trans (fpReal_fmulDown_le _ _)
    (mul_le_mul (prod_pow_down_le hX hY hXl hYl _ _) (hfS_down_le i)
      (fpReal_nonneg _) (by positivity))

lemma rowWt27Down_le {X Y : ℝ} {X_lo Y_lo : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXl : fpReal X_lo ≤ X) (hYl : fpReal Y_lo ≤ Y) (i : Fin 27) :
    fpReal (rowWt27Down X_lo Y_lo i) ≤ stepRealWt X Y ⟨27, by omega⟩ i := by
  unfold rowWt27Down stepRealWt; simp only [show (27 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hc := cScale_pos
  exact le_trans (fpReal_fmulDown_le _ _)
    (mul_le_mul (prod_pow_down_le hX hY hXl hYl _ _) (hfS_down_le i)
      (fpReal_nonneg _) (by positivity))

lemma le_rowWt0Up {X Y : ℝ} {X_hi Y_hi : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXh : X ≤ fpReal X_hi) (hYh : Y ≤ fpReal Y_hi) (i : Fin 27) :
    stepRealWt X Y ⟨0, by omega⟩ i ≤ fpReal (rowWt0Up X_hi Y_hi i) := by
  unfold rowWt0Up stepRealWt; simp only [↓reduceIte]
  have hk := rowCount5_le (rowVal i)
  exact le_prod_pow_up hX hY hXh hYh (by omega) (by omega)

lemma le_rowWtMidUp {X Y : ℝ} {X_hi Y_hi : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXh : X ≤ fpReal X_hi) (hYh : Y ≤ fpReal Y_hi)
    (t : Fin 28) (ht0 : t.1 ≠ 0) (ht27 : t.1 ≠ 27) (i : Fin 27) :
    stepRealWt X Y t i ≤ fpReal (rowWtMidUp X_hi Y_hi i) := by
  unfold rowWtMidUp stepRealWt; simp only [ht0, ht27, ↓reduceIte]
  have hc := cScale_pos
  have hk := rowCount5_le (rowVal i)
  exact le_trans
    (mul_le_mul (le_prod_pow_up hX hY hXh hYh (by omega) (by omega))
      (le_hfS_up i) (by split_ifs <;> positivity) (fpReal_nonneg _))
    (le_fpReal_fmulUp _ _)

lemma le_rowWt27Up {X Y : ℝ} {X_hi Y_hi : Nat} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXh : X ≤ fpReal X_hi) (hYh : Y ≤ fpReal Y_hi) (i : Fin 27) :
    stepRealWt X Y ⟨27, by omega⟩ i ≤ fpReal (rowWt27Up X_hi Y_hi i) := by
  unfold rowWt27Up stepRealWt; simp only [show (27 : Nat) ≠ 0 by decide, ↓reduceIte]
  have hc := cScale_pos
  have hk := rowCount4_le (rowVal i)
  exact le_trans
    (mul_le_mul (le_prod_pow_up hX hY hXh hYh (by omega) (by omega))
      (le_hfS_up i) (by split_ifs <;> positivity) (fpReal_nonneg _))
    (le_fpReal_fmulUp _ _)

/-- Build a single-entry `Mat2N` placing weight `w` at `(sp, tp)`. -/
def mat2Single (sp tp : Bool) (w : Nat) : Mat2N :=
  match sp, tp with
  | false, false => ⟨w, 0, 0, 0⟩
  | false, true  => ⟨0, w, 0, 0⟩
  | true,  false => ⟨0, 0, w, 0⟩
  | true,  true  => ⟨0, 0, 0, w⟩

lemma mat2Single_toR (sp tp : Bool) (w : Nat) (p q : Bool) :
    (mat2Single sp tp w).toR p q = if sp = p ∧ tp = q then fpReal w else 0 := by
  cases sp <;> cases tp <;> cases p <;> cases q <;>
    simp [mat2Single, Mat2N.toR, Mat2N.entry, fpReal_zero]

/-- Aggregate all `i : Fin 27` satisfying `pred i` into a single `Mat2N`. -/
def buildMat2N (isB : Bool) (pred : Fin 27 → Bool) (wt : Fin 27 → Nat) : Mat2N :=
  (List.finRange 27).foldl (fun acc i =>
    if pred i then mat2Add acc (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i)) else acc)
    mat2Zero

lemma buildMat2N_toR (isB : Bool) (pred : Fin 27 → Bool) (wt : Fin 27 → Nat) (p q : Bool) :
    (buildMat2N isB pred wt).toR p q =
      ∑ i : Fin 27, if pred i = true ∧ rowSrcBool isB i = p ∧ rowTgtBool isB i = q
        then fpReal (wt i) else 0 := by
  unfold buildMat2N
  have hfold : ∀ (l : List (Fin 27)) (init : Mat2N),
      (l.foldl (fun acc i =>
        if pred i then mat2Add acc (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i))
        else acc) init).toR p q =
      init.toR p q + (l.map fun i =>
        if pred i = true ∧ rowSrcBool isB i = p ∧ rowTgtBool isB i = q
        then fpReal (wt i) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i is ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; by_cases hp : pred i = true
      · simp only [hp, ↓reduceIte, mat2Add_toR, mat2Single_toR, true_and]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_and, zero_add]
  rw [hfold, mat2Zero_toR, zero_add]
  simp [Fin.sum_univ_def]

/-- Insert `(d, M)` into an association list `List (Int × Mat2N)`, merging equal scores `d`. -/
def insertScore : List (Int × Mat2N) → Int → Mat2N → List (Int × Mat2N)
  | [], d, M => [(d, M)]
  | (d', M') :: rest, d, M =>
    if d' == d then (d', mat2Add M' M) :: rest
    else (d', M') :: insertScore rest d M

/-- Total matrix at score `s` represented by a transition list `tr : List (Int × Mat2N)`. -/
noncomputable def transAtR (tr : List (Int × Mat2N)) (s : Int) (p q : Bool) : ℝ :=
  (tr.map fun x => if x.1 = s then x.2.toR p q else 0).sum

lemma transAtR_insertScore (l : List (Int × Mat2N)) (d : Int) (M : Mat2N) (s : Int) (p q : Bool) :
    transAtR (insertScore l d M) s p q =
      transAtR l s p q + (if d = s then M.toR p q else 0) := by
  induction l with
  | nil => simp [insertScore, transAtR]
  | cons hd tl ih =>
    rcases hd with ⟨d', M'⟩
    unfold insertScore
    by_cases heq : d' = d
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, transAtR, List.map_cons, List.sum_cons, mat2Add_toR]
      split_ifs <;> ring
    · have hb : (d' == d) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte, transAtR, List.map_cons, List.sum_cons]
      have ih' := ih; unfold transAtR at ih'
      rw [ih']; ring

/-- Aggregate all `i : Fin 27` satisfying `pred i` into score-grouped `List (Int × Mat2N)`. -/
def buildTrans (isB : Bool) (pred : Fin 27 → Bool) (score : Fin 27 → Int) (wt : Fin 27 → Nat) :
    List (Int × Mat2N) :=
  (List.finRange 27).foldl (fun acc i =>
    if pred i then
      insertScore acc (score i) (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i))
    else acc) []

lemma buildTrans_transAtR (isB : Bool) (pred : Fin 27 → Bool) (score : Fin 27 → Int)
    (wt : Fin 27 → Nat) (s : Int) (p q : Bool) :
    transAtR (buildTrans isB pred score wt) s p q =
      ∑ i : Fin 27,
        if pred i = true ∧ rowSrcBool isB i = p ∧ rowTgtBool isB i = q ∧ score i = s
        then fpReal (wt i) else 0 := by
  unfold buildTrans
  have hfold : ∀ (l : List (Fin 27)) (init : List (Int × Mat2N)),
      transAtR (l.foldl (fun acc i =>
        if pred i then
          insertScore acc (score i) (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i))
        else acc) init) s p q =
      transAtR init s p q + (l.map fun i =>
        if pred i = true ∧ rowSrcBool isB i = p ∧ rowTgtBool isB i = q ∧ score i = s
        then fpReal (wt i) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i is ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; by_cases hp : pred i = true
      · simp only [hp, ↓reduceIte, transAtR_insertScore, mat2Single_toR, true_and]
        by_cases hsc : score i = s <;> by_cases hsp : rowSrcBool isB i = p <;>
        by_cases htp : rowTgtBool isB i = q <;> simp [hsc, hsp, htp, add_assoc]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_and, zero_add]
  rw [hfold]
  have hnil : transAtR [] s p q = 0 := rfl
  rw [hnil, zero_add]
  simp [Fin.sum_univ_def]

/-- Right-contraction linear functional on a transition list `tr : List (Int × Mat2N)`. -/
noncomputable def evalTrRight (tr : List (Int × Mat2N)) (F : Int → Bool → ℝ) (q : Bool) : ℝ :=
  (tr.map fun p => ∑ b : Bool, F p.1 b * p.2.toR b q).sum

/-- Left-contraction linear functional on a transition list `tr : List (Int × Mat2N)`. -/
noncomputable def evalTrLeft (tr : List (Int × Mat2N)) (G : Int → Bool → ℝ) (p0 : Bool) : ℝ :=
  (tr.map fun p => ∑ b : Bool, p.2.toR p0 b * G p.1 b).sum

lemma evalTrRight_insertScore (l : List (Int × Mat2N)) (d : Int) (M : Mat2N)
    (F : Int → Bool → ℝ) (q : Bool) :
    evalTrRight (insertScore l d M) F q =
      evalTrRight l F q + ∑ b : Bool, F d b * M.toR b q := by
  induction l with
  | nil => simp [insertScore, evalTrRight]
  | cons hd tl ih =>
    rcases hd with ⟨d', M'⟩
    unfold insertScore
    by_cases he : d' = d
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, evalTrRight, List.map_cons, List.sum_cons,
        mat2Add_toR, mul_add, Finset.sum_add_distrib]
      ring
    · have hb : (d' == d) = false := beq_false_of_ne he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, evalTrRight, List.map_cons, List.sum_cons]
      have ih' := ih; unfold evalTrRight at ih'
      rw [ih']; ring

lemma evalTrLeft_insertScore (l : List (Int × Mat2N)) (d : Int) (M : Mat2N)
    (G : Int → Bool → ℝ) (p0 : Bool) :
    evalTrLeft (insertScore l d M) G p0 =
      evalTrLeft l G p0 + ∑ b : Bool, M.toR p0 b * G d b := by
  induction l with
  | nil => simp [insertScore, evalTrLeft]
  | cons hd tl ih =>
    rcases hd with ⟨d', M'⟩
    unfold insertScore
    by_cases he : d' = d
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte, evalTrLeft, List.map_cons, List.sum_cons,
        mat2Add_toR, add_mul, Finset.sum_add_distrib]
      ring
    · have hb : (d' == d) = false := beq_false_of_ne he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, evalTrLeft, List.map_cons, List.sum_cons]
      have ih' := ih; unfold evalTrLeft at ih'
      rw [ih']; ring

lemma evalTrRight_buildTrans (isB : Bool) (pred : Fin 27 → Bool) (score : Fin 27 → Int)
    (wt : Fin 27 → Nat) (F : Int → Bool → ℝ) (q : Bool) :
    evalTrRight (buildTrans isB pred score wt) F q =
      ∑ i : Fin 27, if pred i = true ∧ rowTgtBool isB i = q
        then F (score i) (rowSrcBool isB i) * fpReal (wt i) else 0 := by
  unfold buildTrans
  have hfold : ∀ (l : List (Fin 27)) (init : List (Int × Mat2N)),
      evalTrRight (l.foldl (fun acc i =>
        if pred i then
          insertScore acc (score i) (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i))
        else acc) init) F q =
      evalTrRight init F q + (l.map fun i =>
        if pred i = true ∧ rowTgtBool isB i = q
        then F (score i) (rowSrcBool isB i) * fpReal (wt i) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i is ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; by_cases hp : pred i = true
      · simp only [hp, ↓reduceIte, evalTrRight_insertScore, true_and]
        have hsum : ∑ b : Bool, F (score i) b * (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i)).toR b q =
            if rowTgtBool isB i = q then F (score i) (rowSrcBool isB i) * fpReal (wt i) else 0 := by
          rw [Finset.sum_eq_single (rowSrcBool isB i)]
          · simp [mat2Single_toR]
          · intro b _ hb; simp [mat2Single_toR, hb.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_and, zero_add]
  rw [hfold]
  have hnil : evalTrRight [] F q = 0 := rfl
  rw [hnil, zero_add]
  simp [Fin.sum_univ_def]

lemma evalTrLeft_buildTrans (isB : Bool) (pred : Fin 27 → Bool) (score : Fin 27 → Int)
    (wt : Fin 27 → Nat) (G : Int → Bool → ℝ) (p0 : Bool) :
    evalTrLeft (buildTrans isB pred score wt) G p0 =
      ∑ i : Fin 27, if pred i = true ∧ rowSrcBool isB i = p0
        then fpReal (wt i) * G (score i) (rowTgtBool isB i) else 0 := by
  unfold buildTrans
  have hfold : ∀ (l : List (Fin 27)) (init : List (Int × Mat2N)),
      evalTrLeft (l.foldl (fun acc i =>
        if pred i then
          insertScore acc (score i) (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i))
        else acc) init) G p0 =
      evalTrLeft init G p0 + (l.map fun i =>
        if pred i = true ∧ rowSrcBool isB i = p0
        then fpReal (wt i) * G (score i) (rowTgtBool isB i) else 0).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i is ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]; by_cases hp : pred i = true
      · simp only [hp, ↓reduceIte, evalTrLeft_insertScore, true_and]
        have hsum : ∑ b : Bool, (mat2Single (rowSrcBool isB i) (rowTgtBool isB i) (wt i)).toR p0 b * G (score i) b =
            if rowSrcBool isB i = p0 then fpReal (wt i) * G (score i) (rowTgtBool isB i) else 0 := by
          rw [Finset.sum_eq_single (rowTgtBool isB i)]
          · simp [mat2Single_toR]
          · intro b _ hb; simp [mat2Single_toR, hb.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; ring
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, false_and, zero_add]
  rw [hfold]
  have hnil : evalTrLeft [] G p0 = 0 := rfl
  rw [hnil, zero_add]
  simp [Fin.sum_univ_def]

end
end C4aCapSet
