module

public import CapSetLowerBound.DimPadAndConeFilling

/-!
# Paraboloid Base Bound, 64-Bit Fixed-Point `Nat` Intervals, and 1D `PolyMat` DP Engine

Establishes `2 < capSetConstant` via the 9-point paraboloid in `𝔽₃³`, implements exact pure-`Init`
64-bit fixed-point `Nat` interval arithmetic (`fpScale = 2^64`), and builds the `Mat2N` and shifted
Laurent polynomial `PolyMat` DP engine used to certify walk sums across score shifts.
-/

@[expose] public section

namespace C4aCapSet

section
/-! ## Section 1: Explicit 9-Point Paraboloid Cap Set in `𝔽₃³` (`2 < capSetConstant`) -/

/-- Explicit 9-point paraboloid `{(x, y, x² + y²) : x, y ∈ 𝔽₃} ⊂ 𝔽₃³`, proving `9 ≤ maxCapSet 3`. -/
theorem nine_le_maxCapSet_three : 9 ≤ maxCapSet 3 := by
  let embed : (ZMod 3 × ZMod 3) → (Fin 3 → ZMod 3) := fun p j =>
    match j.val with
    | 0 => p.1
    | 1 => p.2
    | _ => p.1 * p.1 + p.2 * p.2
  have hinj : Function.Injective embed := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
    have h0 : x1 = x2 := by simpa [embed] using congrFun h ⟨0, by omega⟩
    have h1 : y1 = y2 := by simpa [embed] using congrFun h ⟨1, by omega⟩
    exact Prod.ext h0 h1
  let S : Finset (Fin 3 → ZMod 3) := Finset.univ.image embed
  have hS : IsCapSet S := by
    intro a ha b hb c hc hsum
    rcases Finset.mem_image.1 ha with ⟨⟨x1, y1⟩, _, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨⟨x2, y2⟩, _, rfl⟩
    rcases Finset.mem_image.1 hc with ⟨⟨x3, y3⟩, _, rfl⟩
    have h0 : x1 + x2 + x3 = 0 := by simpa [embed] using congrFun hsum ⟨0, by omega⟩
    have h1 : y1 + y2 + y3 = 0 := by simpa [embed] using congrFun hsum ⟨1, by omega⟩
    have h2 : (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2) + (x3 * x3 + y3 * y3) = 0 := by
      simpa [embed] using congrFun hsum ⟨2, by omega⟩
    have hxy : x1 = x2 ∧ x2 = x3 ∧ y1 = y2 ∧ y2 = y3 := by
      have hx3 : x3 = -(x1 + x2) := eq_neg_of_add_eq_zero_left (by linear_combination h0)
      have hy3 : y3 = -(y1 + y2) := eq_neg_of_add_eq_zero_left (by linear_combination h1)
      rw [hx3, hy3] at h2
      have hdec : ∀ u1 v1 u2 v2 : ZMod 3,
          (u1 * u1 + v1 * v1) + (u2 * u2 + v2 * v2) +
            (-(u1 + u2) * -(u1 + u2) + -(v1 + v2) * -(v1 + v2)) = 0 →
          u1 = u2 ∧ v1 = v2 := by decide
      have ⟨hx12, hy12⟩ := hdec x1 y1 x2 y2 h2
      have h3x : x2 + x2 + x2 = 0 := zmod3_add_self_three x2
      have h3y : y2 + y2 + y2 = 0 := zmod3_add_self_three y2
      refine ⟨hx12, ?_, hy12, ?_⟩
      · linear_combination h3x - h0 + hx12
      · linear_combination h3y - h1 + hy12
    rcases hxy with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  have hcard : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [← hcard]
  exact card_le_maxCapSet hS

/-- Strict base lower bound `2 < capSetConstant` (since `2³ = 8 < 9 ≤ maxCapSet 3`). -/
theorem two_lt_capSetConstant : (2 : ℝ) < capSetConstant := by
  have h9 : (9 : ℝ) ≤ (maxCapSet 3 : ℝ) := by exact_mod_cast nine_le_maxCapSet_three
  have hrate := rate_le_capSetConstant (n := 3) (by omega)
  have hlt : (2 : ℝ) < (maxCapSet 3 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) := by
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    have hpow : (2 : ℝ) ^ (3 : ℝ) < (maxCapSet 3 : ℝ) := by linarith
    have h1 := Real.rpow_lt_rpow (by positivity) hpow (show (0 : ℝ) < ((3 : ℕ) : ℝ)⁻¹ by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    simpa [show (3 : ℝ) * ((3 : ℕ) : ℝ)⁻¹ = 1 by norm_num] using h1
  exact lt_of_lt_of_le hlt hrate

/-! ## Section 2: Pure-`Init` 64-Bit Fixed-Point `Nat` Interval Arithmetic -/

/-- Fixed-point scaling factor `2 ^ 64` (GMP-primitive literal `Nat`). -/
def fpScale : Nat := 18446744073709551616

/-- `fpScale - 1 = 2 ^ 64 - 1`, kept as an explicit left addend to avoid unary `Nat.add` reduction on `fpScale`. -/
def fpScaleM1 : Nat := 18446744073709551615

/-- Real interpretation of a 64-bit fixed-point `Nat`: `(a : ℝ) / fpScale`. -/
noncomputable def fpReal (a : Nat) : ℝ := (a : ℝ) / (fpScale : ℝ)

lemma fpScale_pos_nat : 0 < fpScale := by decide
lemma fpScale_pos : (0 : ℝ) < (fpScale : ℝ) := by unfold fpScale; norm_num
lemma fpReal_nonneg (a : Nat) : 0 ≤ fpReal a := div_nonneg (Nat.cast_nonneg a) fpScale_pos.le
lemma fpReal_zero : fpReal 0 = 0 := by simp [fpReal]
lemma fpReal_one : fpReal fpScale = 1 := div_self fpScale_pos.ne'
lemma fpReal_add (a b : Nat) : fpReal (a + b) = fpReal a + fpReal b := by
  unfold fpReal; push_cast; rw [add_div]
lemma fpReal_mono {a b : Nat} (h : a ≤ b) : fpReal a ≤ fpReal b :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 h) fpScale_pos.le
lemma fpReal_strictMono {a b : Nat} (h : a < b) : fpReal a < fpReal b :=
  div_lt_div_of_pos_right (Nat.cast_lt.2 h) fpScale_pos
lemma fpReal_natMul (k a : Nat) : fpReal (k * a) = (k : ℝ) * fpReal a := by
  unfold fpReal; push_cast; ring

/-- Rational lower-bound rounding: `⌊(num / den) * 2^64⌋`. -/
def ratDown (num den : Nat) : Nat := (num * fpScale) / den

/-- Rational upper-bound rounding: `⌈(num / den) * 2^64⌉`. -/
def ratUp (num den : Nat) : Nat := (num * fpScale + den - 1) / den

/-- Fixed-point multiply rounding down: `⌊(a * b) / 2^64⌋`. -/
def fmulDown (a b : Nat) : Nat := (a * b) / fpScale

/-- Fixed-point multiply rounding up: `⌈(a * b) / 2^64⌉`. -/
def fmulUp (a b : Nat) : Nat := (fpScaleM1 + a * b) / fpScale

/-- Fixed-point divide rounding down: `⌊(a * 2^64) / b⌋`. -/
def fdivDown (a b : Nat) : Nat := (a * fpScale) / b

/-- Fixed-point divide rounding up: `⌈(a * 2^64) / b⌉`. -/
def fdivUp (a b : Nat) : Nat := (a * fpScale + b - 1) / b

/-- Structural-recursion fixed-point binary power rounding down (zero `WellFounded.fix`). -/
def fpowDownAux : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, e => if e == 0 then acc else 0
  | fuel + 1, acc, base, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then fmulDown acc base else acc
      fpowDownAux fuel acc' (fmulDown base base) (e / 2)

def fpowDown (a e : Nat) : Nat := fpowDownAux 11 fpScale a e

/-- Structural-recursion fixed-point binary power rounding up (valid for `e < 2 ^ fuel`). -/
def fpowUpAux : Nat → Nat → Nat → Nat → Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then fmulUp acc base else acc
      fpowUpAux fuel acc' (fmulUp base base) (e / 2)

def fpowUp (a e : Nat) : Nat := fpowUpAux 11 fpScale a e

lemma fpReal_ratDown_le {num den : Nat} (hd : 0 < den) :
    fpReal (ratDown num den) ≤ (num : ℝ) / (den : ℝ) := by
  unfold fpReal ratDown
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.2 hd
  rw [div_le_div_iff₀ fpScale_pos hdR]
  have hmul : ((num * fpScale) / den) * den ≤ num * fpScale := Nat.div_mul_le_self _ _
  exact_mod_cast hmul

lemma le_fpReal_ratUp {num den : Nat} (hd : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ fpReal (ratUp num den) := by
  unfold fpReal ratUp
  have hdR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.2 hd
  rw [div_le_div_iff₀ hdR fpScale_pos]
  have hmul : num * fpScale ≤ ((num * fpScale + den - 1) / den) * den := by
    have hdiv := Nat.div_add_mod (num * fpScale + den - 1) den
    have hmod := Nat.mod_lt (num * fpScale + den - 1) hd
    rw [mul_comm] at hdiv; omega
  exact_mod_cast hmul

lemma fpReal_fmulDown_le (a b : Nat) : fpReal (fmulDown a b) ≤ fpReal a * fpReal b := by
  unfold fpReal fmulDown
  rw [div_mul_div_comm, div_le_div_iff₀ fpScale_pos (mul_pos fpScale_pos fpScale_pos)]
  have hmul : ((a * b) / fpScale) * fpScale ≤ a * b := Nat.div_mul_le_self _ _
  have hR : (((a * b) / fpScale : Nat) : ℝ) * (fpScale : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast hmul
  nlinarith [fpScale_pos]

lemma le_fpReal_fmulUp (a b : Nat) : fpReal a * fpReal b ≤ fpReal (fmulUp a b) := by
  unfold fpReal fmulUp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos fpScale_pos fpScale_pos) fpScale_pos]
  have hM1 : fpScaleM1 + 1 = fpScale := by decide
  have hmul : a * b ≤ ((fpScaleM1 + a * b) / fpScale) * fpScale := by
    have hdiv := Nat.div_add_mod (fpScaleM1 + a * b) fpScale
    have hmod := Nat.mod_lt (fpScaleM1 + a * b) fpScale_pos_nat
    rw [mul_comm] at hdiv; omega
  have hR : (a : ℝ) * (b : ℝ) ≤ (((fpScaleM1 + a * b) / fpScale : Nat) : ℝ) * (fpScale : ℝ) := by
    exact_mod_cast hmul
  nlinarith [fpScale_pos]

lemma fpReal_fdivDown_le {a b : Nat} (hb : 0 < b) :
    fpReal (fdivDown a b) ≤ fpReal a / fpReal b := by
  unfold fpReal fdivDown
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hdiv_eq : ((a : ℝ) / (fpScale : ℝ)) / ((b : ℝ) / (fpScale : ℝ)) = (a : ℝ) / (b : ℝ) := by
    field_simp [fpScale_pos.ne']
  rw [hdiv_eq, div_le_div_iff₀ fpScale_pos hbR]
  have hmul : ((a * fpScale) / b) * b ≤ a * fpScale := Nat.div_mul_le_self _ _
  exact_mod_cast hmul

lemma le_fpReal_fdivUp {a b : Nat} (hb : 0 < b) :
    fpReal a / fpReal b ≤ fpReal (fdivUp a b) := by
  unfold fpReal fdivUp
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hdiv_eq : ((a : ℝ) / (fpScale : ℝ)) / ((b : ℝ) / (fpScale : ℝ)) = (a : ℝ) / (b : ℝ) := by
    field_simp [fpScale_pos.ne']
  rw [hdiv_eq, div_le_div_iff₀ hbR fpScale_pos]
  have hmul : a * fpScale ≤ ((a * fpScale + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a * fpScale + b - 1) b
    have hmod := Nat.mod_lt (a * fpScale + b - 1) hb
    rw [mul_comm] at hdiv; omega
  exact_mod_cast hmul

lemma fpReal_fpowDownAux_le : ∀ (fuel acc base e : Nat) {x : ℝ},
    0 ≤ x → fpReal base ≤ x → fpReal (fpowDownAux fuel acc base e) ≤ fpReal acc * x ^ e
  | 0, acc, _, e, x, hx, _ => by
    unfold fpowDownAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [beq_iff_eq, he, ↓reduceIte, fpReal_zero]
      exact mul_nonneg (fpReal_nonneg acc) (pow_nonneg hx e)
  | fuel + 1, acc, base, e, x, hx, hbx => by
    unfold fpowDownAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [beq_iff_eq, he, ↓reduceIte]
      have hbb : fpReal (fmulDown base base) ≤ x * x :=
        le_trans (fpReal_fmulDown_le base base) (mul_le_mul hbx hbx (fpReal_nonneg base) hx)
      have hdiv_mod : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hih := fpReal_fpowDownAux_le fuel (fmulDown acc base) (fmulDown base base) (e / 2)
          (mul_nonneg hx hx) hbb
        have hab : fpReal (fmulDown acc base) ≤ fpReal acc * x :=
          le_trans (fpReal_fmulDown_le acc base)
            (mul_le_mul_of_nonneg_left hbx (fpReal_nonneg acc))
        calc fpReal (fpowDownAux fuel (fmulDown acc base) (fmulDown base base) (e / 2))
            ≤ fpReal (fmulDown acc base) * (x * x) ^ (e / 2) := hih
          _ ≤ (fpReal acc * x) * (x * x) ^ (e / 2) :=
              mul_le_mul_of_nonneg_right hab (pow_nonneg (mul_nonneg hx hx) _)
          _ = fpReal acc * x ^ e := by
              rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · have heven : e % 2 = 0 := by omega
        simp only [heven, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hih := fpReal_fpowDownAux_le fuel acc (fmulDown base base) (e / 2)
          (mul_nonneg hx hx) hbb
        calc fpReal (fpowDownAux fuel acc (fmulDown base base) (e / 2))
            ≤ fpReal acc * (x * x) ^ (e / 2) := hih
          _ = fpReal acc * x ^ e := by
              rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]

lemma fpReal_fpowDown_le {a e : Nat} {x : ℝ} (hx : 0 ≤ x) (hax : fpReal a ≤ x) :
    fpReal (fpowDown a e) ≤ x ^ e := by
  have h := fpReal_fpowDownAux_le 11 fpScale a e hx hax
  rwa [fpReal_one, one_mul] at h

lemma le_fpReal_fpowUpAux : ∀ (fuel acc base e : Nat) {x : ℝ},
    0 ≤ x → x ≤ fpReal base → e < 2 ^ fuel → fpReal acc * x ^ e ≤ fpReal (fpowUpAux fuel acc base e)
  | 0, acc, _, e, _, _, _, hlt => by
    have he : e = 0 := by simp at hlt; omega
    subst he; simp [fpowUpAux]
  | fuel + 1, acc, base, e, x, hx, hxb, hlt => by
    unfold fpowUpAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [beq_iff_eq, he, ↓reduceIte]
      have hlt2 : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hbb : x * x ≤ fpReal (fmulUp base base) :=
        le_trans (mul_le_mul hxb hxb hx (fpReal_nonneg base)) (le_fpReal_fmulUp base base)
      have hdiv_mod : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hih := le_fpReal_fpowUpAux fuel (fmulUp acc base) (fmulUp base base) (e / 2)
          (mul_nonneg hx hx) hbb hlt2
        have hab : fpReal acc * x ≤ fpReal (fmulUp acc base) :=
          le_trans (mul_le_mul_of_nonneg_left hxb (fpReal_nonneg acc)) (le_fpReal_fmulUp acc base)
        calc fpReal acc * x ^ e
            = (fpReal acc * x) * (x * x) ^ (e / 2) := by
              rw [← sq, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
          _ ≤ fpReal (fmulUp acc base) * (x * x) ^ (e / 2) :=
              mul_le_mul_of_nonneg_right hab (pow_nonneg (mul_nonneg hx hx) _)
          _ ≤ _ := hih
      · have heven : e % 2 = 0 := by omega
        simp only [heven, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
        have hih := le_fpReal_fpowUpAux fuel acc (fmulUp base base) (e / 2)
          (mul_nonneg hx hx) hbb hlt2
        calc fpReal acc * x ^ e
            = fpReal acc * (x * x) ^ (e / 2) := by
              rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
          _ ≤ _ := hih

lemma le_fpReal_fpowUp {a e : Nat} {x : ℝ} (hx : 0 ≤ x) (hxa : x ≤ fpReal a) (he : e < 2048) :
    x ^ e ≤ fpReal (fpowUp a e) := by
  have h := le_fpReal_fpowUpAux 11 fpScale a e hx hxa (by norm_num; omega)
  rwa [fpReal_one, one_mul] at h

/-! ## Section 3: Pure-`Init` `Mat2N` and 1D Shifted-Score `PolyMat` DP Engine -/

/-- Exact 2×2 fixed-point `Nat` matrix (`0 = false`, `1 = true`). -/
structure Mat2N where
  m00 : Nat
  m01 : Nat
  m10 : Nat
  m11 : Nat
  deriving DecidableEq

def Mat2N.entry (M : Mat2N) : Bool → Bool → Nat
  | false, false => M.m00
  | false, true  => M.m01
  | true,  false => M.m10
  | true,  true  => M.m11

noncomputable def Mat2N.toR (M : Mat2N) : Mat2R := fun a b => fpReal (M.entry a b)

def mat2Zero : Mat2N := ⟨0, 0, 0, 0⟩
def mat2Id : Mat2N := ⟨fpScale, 0, 0, fpScale⟩

def mat2Add (A B : Mat2N) : Mat2N :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def mat2MulDown (A B : Mat2N) : Mat2N :=
  ⟨fmulDown A.m00 B.m00 + fmulDown A.m01 B.m10,
   fmulDown A.m00 B.m01 + fmulDown A.m01 B.m11,
   fmulDown A.m10 B.m00 + fmulDown A.m11 B.m10,
   fmulDown A.m10 B.m01 + fmulDown A.m11 B.m11⟩

def mat2MulUp (A B : Mat2N) : Mat2N :=
  ⟨fmulUp A.m00 B.m00 + fmulUp A.m01 B.m10,
   fmulUp A.m00 B.m01 + fmulUp A.m01 B.m11,
   fmulUp A.m10 B.m00 + fmulUp A.m11 B.m10,
   fmulUp A.m10 B.m01 + fmulUp A.m11 B.m11⟩

def mat2PowDown (M : Mat2N) : Nat → Mat2N
  | 0 => mat2Id
  | k + 1 => mat2MulDown (mat2PowDown M k) M

def mat2PowUp (M : Mat2N) : Nat → Mat2N
  | 0 => mat2Id
  | k + 1 => mat2MulUp (mat2PowUp M k) M

lemma mat2Zero_toR (a b : Bool) : mat2Zero.toR a b = 0 := by
  cases a <;> cases b <;> simp [Mat2N.toR, Mat2N.entry, mat2Zero, fpReal_zero]

lemma mat2Id_toR (a b : Bool) : mat2Id.toR a b = matId a b := by
  cases a <;> cases b <;> simp [Mat2N.toR, Mat2N.entry, mat2Id, matId, fpReal_one, fpReal_zero]

lemma mat2Add_toR (A B : Mat2N) (a b : Bool) :
    (mat2Add A B).toR a b = A.toR a b + B.toR a b := by
  cases a <;> cases b <;> simp [Mat2N.toR, Mat2N.entry, mat2Add, fpReal_add]

lemma mat2MulDown_le (A B : Mat2N) (a c : Bool) :
    (mat2MulDown A B).toR a c ≤ matMul A.toR B.toR a c := by
  unfold matMul; rw [Fintype.sum_bool]
  cases a <;> cases c
  · change fpReal (fmulDown A.m00 B.m00 + fmulDown A.m01 B.m10) ≤ fpReal A.m01 * fpReal B.m10 + fpReal A.m00 * fpReal B.m00
    rw [fpReal_add, add_comm (fpReal A.m01 * fpReal B.m10)]
    exact add_le_add (fpReal_fmulDown_le A.m00 B.m00) (fpReal_fmulDown_le A.m01 B.m10)
  · change fpReal (fmulDown A.m00 B.m01 + fmulDown A.m01 B.m11) ≤ fpReal A.m01 * fpReal B.m11 + fpReal A.m00 * fpReal B.m01
    rw [fpReal_add, add_comm (fpReal A.m01 * fpReal B.m11)]
    exact add_le_add (fpReal_fmulDown_le A.m00 B.m01) (fpReal_fmulDown_le A.m01 B.m11)
  · change fpReal (fmulDown A.m10 B.m00 + fmulDown A.m11 B.m10) ≤ fpReal A.m11 * fpReal B.m10 + fpReal A.m10 * fpReal B.m00
    rw [fpReal_add, add_comm (fpReal A.m11 * fpReal B.m10)]
    exact add_le_add (fpReal_fmulDown_le A.m10 B.m00) (fpReal_fmulDown_le A.m11 B.m10)
  · change fpReal (fmulDown A.m10 B.m01 + fmulDown A.m11 B.m11) ≤ fpReal A.m11 * fpReal B.m11 + fpReal A.m10 * fpReal B.m01
    rw [fpReal_add, add_comm (fpReal A.m11 * fpReal B.m11)]
    exact add_le_add (fpReal_fmulDown_le A.m10 B.m01) (fpReal_fmulDown_le A.m11 B.m11)

lemma le_mat2MulUp (A B : Mat2N) (a c : Bool) :
    matMul A.toR B.toR a c ≤ (mat2MulUp A B).toR a c := by
  unfold matMul; rw [Fintype.sum_bool]
  cases a <;> cases c
  · change fpReal A.m01 * fpReal B.m10 + fpReal A.m00 * fpReal B.m00 ≤ fpReal (fmulUp A.m00 B.m00 + fmulUp A.m01 B.m10)
    rw [fpReal_add, add_comm (fpReal (fmulUp A.m00 B.m00))]
    exact add_le_add (le_fpReal_fmulUp A.m01 B.m10) (le_fpReal_fmulUp A.m00 B.m00)
  · change fpReal A.m01 * fpReal B.m11 + fpReal A.m00 * fpReal B.m01 ≤ fpReal (fmulUp A.m00 B.m01 + fmulUp A.m01 B.m11)
    rw [fpReal_add, add_comm (fpReal (fmulUp A.m00 B.m01))]
    exact add_le_add (le_fpReal_fmulUp A.m01 B.m11) (le_fpReal_fmulUp A.m00 B.m01)
  · change fpReal A.m11 * fpReal B.m10 + fpReal A.m10 * fpReal B.m00 ≤ fpReal (fmulUp A.m10 B.m00 + fmulUp A.m11 B.m10)
    rw [fpReal_add, add_comm (fpReal (fmulUp A.m10 B.m00))]
    exact add_le_add (le_fpReal_fmulUp A.m11 B.m10) (le_fpReal_fmulUp A.m10 B.m00)
  · change fpReal A.m11 * fpReal B.m11 + fpReal A.m10 * fpReal B.m01 ≤ fpReal (fmulUp A.m10 B.m01 + fmulUp A.m11 B.m11)
    rw [fpReal_add, add_comm (fpReal (fmulUp A.m10 B.m01))]
    exact add_le_add (le_fpReal_fmulUp A.m11 B.m11) (le_fpReal_fmulUp A.m10 B.m01)

lemma matMul_mono {A1 A2 B1 B2 : Mat2R}
    (hA1 : ∀ a b, 0 ≤ A1 a b) (hB2 : ∀ a b, 0 ≤ B2 a b)
    (hA : ∀ a b, A1 a b ≤ A2 a b) (hB : ∀ a b, B1 a b ≤ B2 a b) (a c : Bool) :
    matMul A1 B1 a c ≤ matMul A2 B2 a c := by
  unfold matMul
  refine Finset.sum_le_sum fun b _ => ?_
  calc A1 a b * B1 b c ≤ A1 a b * B2 b c := mul_le_mul_of_nonneg_left (hB b c) (hA1 a b)
    _ ≤ A2 a b * B2 b c := mul_le_mul_of_nonneg_right (hA a b) (hB2 b c)

/-- 1D Laurent polynomial with `Mat2N` coefficients: coefficient `k` sits at score `off + k`. -/
structure PolyMat where
  off : Int
  coeffs : List Mat2N

def PolyMat.zero : PolyMat := ⟨0, []⟩
def PolyMat.one : PolyMat := ⟨0, [mat2Id]⟩

def PolyMat.atScore (P : PolyMat) (s : Int) : Mat2N :=
  if s < P.off then mat2Zero
  else P.coeffs.getD (s - P.off).toNat mat2Zero

def listAddMat : List Mat2N → List Mat2N → List Mat2N
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => mat2Add x y :: listAddMat xs ys

lemma listAddMat_getD : ∀ (xs ys : List Mat2N) (k : Nat),
    (listAddMat xs ys).getD k mat2Zero = mat2Add (xs.getD k mat2Zero) (ys.getD k mat2Zero)
  | [], ys, k => by
    simp only [listAddMat, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
    cases h : ys[k]? with
    | none => rfl
    | some y => cases y; simp [mat2Add, mat2Zero]
  | x :: xs, [], k => by
    simp only [listAddMat, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
    cases h : (x :: xs)[k]? with
    | none => rfl
    | some v => cases v; simp [mat2Add, mat2Zero]
  | x :: xs, y :: ys, 0 => by simp [listAddMat]
  | x :: xs, y :: ys, k + 1 => by simpa [listAddMat] using listAddMat_getD xs ys k

lemma replicate_append_getD (n : Nat) (xs : List Mat2N) (k : Nat) :
    (List.replicate n mat2Zero ++ xs).getD k mat2Zero =
      if k < n then mat2Zero else xs.getD (k - n) mat2Zero := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hk : k < n
  · rw [List.getElem?_append_left (by simp [hk]), List.getElem?_replicate]
    simp [hk]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [hk]

def PolyMat.add (P Q : PolyMat) : PolyMat :=
  if P.coeffs.isEmpty then Q
  else if Q.coeffs.isEmpty then P
  else
    let o := min P.off Q.off
    let cs1 := List.replicate (P.off - o).toNat mat2Zero ++ P.coeffs
    let cs2 := List.replicate (Q.off - o).toNat mat2Zero ++ Q.coeffs
    ⟨o, listAddMat cs1 cs2⟩

lemma PolyMat.atScore_zero (s : Int) : PolyMat.zero.atScore s = mat2Zero := by
  unfold PolyMat.atScore PolyMat.zero; split_ifs <;> rfl

private lemma atScore_pad_eq (R : PolyMat) {o s : Int} (ho : o ≤ R.off) (hs : ¬ s < o) :
    (if (s - o).toNat < (R.off - o).toNat then mat2Zero
     else R.coeffs.getD ((s - o).toNat - (R.off - o).toNat) mat2Zero) = R.atScore s := by
  unfold PolyMat.atScore
  by_cases hlt : s < R.off
  · have hltN : (s - o).toNat < (R.off - o).toNat := by omega
    simp [hlt, hltN]
  · have hgeN : ¬((s - o).toNat < (R.off - o).toNat) := by omega
    have hsub : (s - o).toNat - (R.off - o).toNat = (s - R.off).toNat := by omega
    simp [hlt, hgeN, hsub]

lemma PolyMat.atScore_add (P Q : PolyMat) (s : Int) (a b : Bool) :
    ((P.add Q).atScore s).toR a b = (P.atScore s).toR a b + (Q.atScore s).toR a b := by
  unfold PolyMat.add
  cases hP : P.coeffs.isEmpty
  · cases hQ : Q.coeffs.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      set o := min P.off Q.off
      have hoP : o ≤ P.off := min_le_left _ _
      have hoQ : o ≤ Q.off := min_le_right _ _
      by_cases hs : s < o
      · have hsP : s < P.off := lt_of_lt_of_le hs hoP
        have hsQ : s < Q.off := lt_of_lt_of_le hs hoQ
        simp only [PolyMat.atScore, hs, hsP, hsQ, ↓reduceIte, mat2Zero_toR, add_zero]
      · simp only [PolyMat.atScore, hs, ↓reduceIte]
        rw [listAddMat_getD, mat2Add_toR, replicate_append_getD, replicate_append_getD,
          atScore_pad_eq P hoP hs, atScore_pad_eq Q hoQ hs]
        rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnil : Q.coeffs = [] := List.isEmpty_iff.1 hQ
      have hq0 : Q.atScore s = mat2Zero := by unfold PolyMat.atScore; rw [hnil]; split_ifs <;> rfl
      rw [hq0, mat2Zero_toR, add_zero]
  · simp only [↓reduceIte]
    have hnil : P.coeffs = [] := List.isEmpty_iff.1 hP
    have hp0 : P.atScore s = mat2Zero := by unfold PolyMat.atScore; rw [hnil]; split_ifs <;> rfl
    rw [hp0, mat2Zero_toR, zero_add]

def PolyMat.shiftMulUp (P : PolyMat) (d : Int) (T : Mat2N) : PolyMat :=
  ⟨P.off + d, P.coeffs.map (mat2MulUp · T)⟩

def PolyMat.leftShiftMulUp (M0 : Mat2N) (d : Int) (P : PolyMat) : PolyMat :=
  ⟨d + P.off, P.coeffs.map (mat2MulUp M0 ·)⟩

lemma PolyMat.le_atScore_shiftMulUp (P : PolyMat) (d : Int) (T : Mat2N) (s : Int) (a c : Bool) :
    matMul (P.atScore (s - d)).toR T.toR a c ≤ ((P.shiftMulUp d T).atScore s).toR a c := by
  unfold PolyMat.atScore PolyMat.shiftMulUp
  by_cases hs : s < P.off + d
  · have hs' : s - d < P.off := by omega
    simp only [hs, hs', ↓reduceIte, matMul, mat2Zero_toR, zero_mul, Finset.sum_const_zero, le_refl]
  · have hs' : ¬(s - d < P.off) := by omega
    have hidx : (s - (P.off + d)).toNat = (s - d - P.off).toNat := by omega
    simp only [hs, hs', ↓reduceIte, hidx, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : P.coeffs[(s - d - P.off).toNat]? with
    | none =>
      simp only [Option.map_none, Option.getD_none, matMul, mat2Zero_toR, zero_mul,
        Finset.sum_const_zero, le_refl]
    | some M =>
      simp only [Option.map_some, Option.getD_some]
      exact le_mat2MulUp M T a c

lemma PolyMat.le_atScore_leftShiftMulUp (M0 : Mat2N) (d : Int) (P : PolyMat) (s : Int) (a c : Bool) :
    matMul M0.toR (P.atScore (s - d)).toR a c ≤ ((P.leftShiftMulUp M0 d).atScore s).toR a c := by
  unfold PolyMat.atScore PolyMat.leftShiftMulUp
  by_cases hs : s < d + P.off
  · have hs' : s - d < P.off := by omega
    simp only [hs, hs', ↓reduceIte, matMul, mat2Zero_toR, mul_zero, Finset.sum_const_zero, le_refl]
  · have hs' : ¬(s - d < P.off) := by omega
    have hidx : (s - (d + P.off)).toNat = (s - d - P.off).toNat := by omega
    simp only [hs, hs', ↓reduceIte, hidx, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : P.coeffs[(s - d - P.off).toNat]? with
    | none =>
      simp only [Option.map_none, Option.getD_none, matMul, mat2Zero_toR, mul_zero,
        Finset.sum_const_zero, le_refl]
    | some M =>
      simp only [Option.map_some, Option.getD_some]
      exact le_mat2MulUp M0 M a c

/-- One right-multiplication step of a `PolyMat` by a list of `(shift, Mat2N)` transitions. -/
def PolyMat.stepRightUp (P : PolyMat) (tr : List (Int × Mat2N)) : PolyMat :=
  tr.foldl (fun acc p => acc.add (P.shiftMulUp p.1 p.2)) PolyMat.zero

/-- Left-multiplication of a `PolyMat` by a list of `(shift, Mat2N)` step-0 transitions. -/
def PolyMat.stepLeftUp (tr : List (Int × Mat2N)) (P : PolyMat) : PolyMat :=
  tr.foldl (fun acc p => acc.add (P.leftShiftMulUp p.2 p.1)) PolyMat.zero

lemma foldl_add_toR {α : Type} (l : List α) (f : α → PolyMat) (init : PolyMat) (s : Int) (a c : Bool) :
    ((l.foldl (fun acc x => acc.add (f x)) init).atScore s).toR a c =
      (init.atScore s).toR a c + (l.map fun x => ((f x).atScore s).toR a c).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init.add (f x)), PolyMat.atScore_add]
    ring

private lemma list_sum_map_le {α : Type} (l : List α) (f g : α → ℝ) (hle : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (hle x) ih

lemma PolyMat.le_atScore_stepRightUp (P : PolyMat) (tr : List (Int × Mat2N)) (s : Int) (a c : Bool) :
    (tr.map fun p => matMul (P.atScore (s - p.1)).toR p.2.toR a c).sum ≤
      ((P.stepRightUp tr).atScore s).toR a c := by
  unfold PolyMat.stepRightUp
  rw [foldl_add_toR, PolyMat.atScore_zero, mat2Zero_toR, zero_add]
  exact list_sum_map_le tr _ _ fun p => P.le_atScore_shiftMulUp p.1 p.2 s a c

lemma PolyMat.le_atScore_stepLeftUp (tr : List (Int × Mat2N)) (P : PolyMat) (s : Int) (a c : Bool) :
    (tr.map fun p => matMul p.2.toR (P.atScore (s - p.1)).toR a c).sum ≤
      ((P.stepLeftUp tr).atScore s).toR a c := by
  unfold PolyMat.stepLeftUp
  rw [foldl_add_toR, PolyMat.atScore_zero, mat2Zero_toR, zero_add]
  exact list_sum_map_le tr _ _ fun p => P.le_atScore_leftShiftMulUp p.2 p.1 s a c

/-- Repeat `PolyMat.stepRightUp` `k` times. -/
def PolyMat.iterRightUp (tr : List (Int × Mat2N)) : Nat → PolyMat → PolyMat
  | 0, P => P
  | k + 1, P => PolyMat.iterRightUp tr k (P.stepRightUp tr)

/-- Sum of traces `M.m00 + M.m11` over all coefficients of `P` satisfying `badPred (P.off + idx)`. -/
def PolyMat.sumBadTraceAux (badPred : Int → Bool) : Int → List Mat2N → Nat
  | _, [] => 0
  | s, M :: rest =>
    (if badPred s then M.m00 + M.m11 else 0) + PolyMat.sumBadTraceAux badPred (s + 1) rest

def PolyMat.sumBadTrace (badPred : Int → Bool) (P : PolyMat) : Nat :=
  PolyMat.sumBadTraceAux badPred P.off P.coeffs

lemma PolyMat.sumBadTraceAux_eq_sum (badPred : Int → Bool) (off : Int) (cs : List Mat2N) :
    fpReal (PolyMat.sumBadTraceAux badPred off cs) =
      ∑ k : Fin cs.length,
        if badPred (off + k.val) then
          (cs[k.val]).toR false false + (cs[k.val]).toR true true
        else 0 := by
  induction cs generalizing off with
  | nil => simp [PolyMat.sumBadTraceAux, fpReal_zero]
  | cons M rest ih =>
    simp only [PolyMat.sumBadTraceAux, fpReal_add, ih (off + 1), List.length_cons,
      Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero, Nat.cast_zero, add_zero]
      split_ifs <;> simp [Mat2N.toR, Mat2N.entry, fpReal_add, fpReal_zero]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hs : off + 1 + (k.val : Int) = off + ((k.val + 1 : Nat) : Int) := by omega
      simp [hs]

lemma PolyMat.sum_bad_le_sumBadTrace (badPred : Int → Bool) (P : PolyMat) (S : Finset Int)
    (hS : ∀ s ∈ S, badPred s = true) :
    ∑ s ∈ S, ((P.atScore s).toR false false + (P.atScore s).toR true true) ≤
      fpReal (P.sumBadTrace badPred) := by
  unfold PolyMat.sumBadTrace
  rw [PolyMat.sumBadTraceAux_eq_sum]
  let InRange := S.filter fun s => P.off ≤ s ∧ (s - P.off).toNat < P.coeffs.length
  have hout : ∑ s ∈ S.filter (fun s => ¬(P.off ≤ s ∧ (s - P.off).toNat < P.coeffs.length)),
      ((P.atScore s).toR false false + (P.atScore s).toR true true) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hnot := (Finset.mem_filter.1 hs).2
    have hz : P.atScore s = mat2Zero := by
      unfold PolyMat.atScore
      by_cases hlt : s < P.off
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
        have hge : P.coeffs.length ≤ (s - P.off).toNat := by omega
        rw [List.getElem?_eq_none hge]; rfl
    rw [hz, mat2Zero_toR, mat2Zero_toR, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun s => P.off ≤ s ∧ (s - P.off).toNat < P.coeffs.length),
    hout, add_zero]
  let GoodIdx : Finset (Fin P.coeffs.length) :=
    Finset.univ.filter fun k => P.off + (k.val : Int) ∈ InRange
  have hbij : ∑ s ∈ InRange, ((P.atScore s).toR false false + (P.atScore s).toR true true) =
      ∑ k ∈ GoodIdx,
        if badPred (P.off + (k.val : Int)) then
          (P.coeffs[k.val]).toR false false + (P.coeffs[k.val]).toR true true
        else 0 := by
    refine Finset.sum_bij (fun s hs => ⟨(s - P.off).toNat, (Finset.mem_filter.1 hs).2.2⟩) ?_ ?_ ?_ ?_
    · intro s hs
      have hge := (Finset.mem_filter.1 hs).2.1
      have heq : P.off + ((s - P.off).toNat : Int) = s := by omega
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [heq]⟩
    · intro s1 hs1 s2 hs2 heq
      have hge1 := (Finset.mem_filter.1 hs1).2.1
      have hge2 := (Finset.mem_filter.1 hs2).2.1
      have hval := congrArg Fin.val heq
      dsimp at hval; omega
    · intro k hk
      have hmem : P.off + (k.val : Int) ∈ InRange := (Finset.mem_filter.1 hk).2
      refine ⟨P.off + (k.val : Int), hmem, Fin.ext (by dsimp; omega)⟩
    · intro s hs
      have hmemS := (Finset.mem_filter.1 hs).1
      have hge := (Finset.mem_filter.1 hs).2.1
      have hlt := (Finset.mem_filter.1 hs).2.2
      have heq : P.off + ((s - P.off).toNat : Int) = s := by omega
      have hbad : badPred (P.off + ((s - P.off).toNat : Int)) = true := by rw [heq]; exact hS s hmemS
      simp only [hbad, ↓reduceIte, PolyMat.atScore, show ¬(s < P.off) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hbij]
  refine Finset.sum_le_univ_sum_of_nonneg fun k => ?_
  split_ifs
  · exact add_nonneg (fpReal_nonneg _) (fpReal_nonneg _)
  · exact le_refl 0

end
end C4aCapSet
