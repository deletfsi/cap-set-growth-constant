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
# Cap-Set Growth Fundamentals and Two-Color Slot Algebra

Establishes basic properties of `IsCapSet`, `maxCapSet`, `capSetConstant`, supermultiplicativity,
subsequential lower-bound extraction, and the `TwoColorSlot` / `GluedBlock` gluing calculus.
-/

@[expose] public section

namespace C4aCapSet

section

/-- A finite subset `S ⊆ (Fin n → ZMod 3)` is a cap set if every three-term solution `a + b + c = 0` in `S` is trivial. -/
def IsCapSet {n : ℕ} (S : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b + c = 0 → a = b ∧ b = c

/-- Maximum cardinality of a cap set in `𝔽₃ⁿ`. -/
noncomputable def maxCapSet (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCapSet S ∧ S.card = k}

/-- Asymptotic cap-set constant `C_4a := sup_{n ≥ 1} (maxCapSet n)^(1/n)`. -/
noncomputable def capSetConstant : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)}

lemma card_le_three_pow {n : ℕ} (S : Finset (Fin n → ZMod 3)) : S.card ≤ 3 ^ n := by
  simpa [Fintype.card_pi, ZMod.card] using Finset.card_le_univ S

lemma capSetCards_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCapSet S ∧ S.card = k} :=
  ⟨3 ^ n, fun _ ⟨S, _, hS⟩ => hS ▸ card_le_three_pow S⟩

lemma isCapSet_singleton {n : ℕ} (x : Fin n → ZMod 3) : IsCapSet ({x} : Finset (Fin n → ZMod 3)) :=
  fun _ ha _ hb _ hc _ => by
    simp only [Finset.mem_singleton] at ha hb hc
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

lemma one_le_maxCapSet (n : ℕ) : 1 ≤ maxCapSet n :=
  le_csSup (capSetCards_bddAbove n) ⟨{0}, isCapSet_singleton 0, Finset.card_singleton 0⟩

lemma card_le_maxCapSet {n : ℕ} {S : Finset (Fin n → ZMod 3)} (hS : IsCapSet S) :
    S.card ≤ maxCapSet n :=
  le_csSup (capSetCards_bddAbove n) ⟨S, hS, rfl⟩

lemma maxCapSet_le_three_pow (n : ℕ) : maxCapSet n ≤ 3 ^ n :=
  csSup_le ⟨1, {0}, isCapSet_singleton 0, Finset.card_singleton 0⟩ fun _ ⟨S, _, hS⟩ =>
    hS ▸ card_le_three_pow S

lemma exists_maxCapSet (n : ℕ) :
    ∃ S : Finset (Fin n → ZMod 3), IsCapSet S ∧ S.card = maxCapSet n :=
  have hne : Set.Nonempty {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCapSet S ∧ S.card = k} :=
    ⟨1, {0}, isCapSet_singleton 0, Finset.card_singleton 0⟩
  Nat.sSup_mem hne (capSetCards_bddAbove n)

private lemma fin_append_injective {m n : ℕ} :
    Function.Injective (fun p : (Fin m → ZMod 3) × (Fin n → ZMod 3) => Fin.append p.1 p.2) := by
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simpa [Fin.append_left] using congrFun h (Fin.castAdd n i)
  · simpa [Fin.append_right] using congrFun h (Fin.natAdd m j)

lemma isCapSet_product {m n : ℕ}
    {A : Finset (Fin m → ZMod 3)} {B : Finset (Fin n → ZMod 3)}
    (hA : IsCapSet A) (hB : IsCapSet B) :
    IsCapSet ((A ×ˢ B).image (fun p => Fin.append p.1 p.2)) := by
  intro x hx y hy z hz hsum
  rcases Finset.mem_image.mp hx with ⟨⟨a1, b1⟩, hp1, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨⟨a2, b2⟩, hp2, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨⟨a3, b3⟩, hp3, rfl⟩
  rw [Finset.mem_product] at hp1 hp2 hp3
  have hsumA : a1 + a2 + a3 = 0 := funext fun i => by
    simpa [Pi.add_apply, Fin.append_left] using congrFun hsum (Fin.castAdd n i)
  have hsumB : b1 + b2 + b3 = 0 := funext fun j => by
    simpa [Pi.add_apply, Fin.append_right] using congrFun hsum (Fin.natAdd m j)
  obtain ⟨rfl, rfl⟩ := hA a1 hp1.1 a2 hp2.1 a3 hp3.1 hsumA
  obtain ⟨rfl, rfl⟩ := hB b1 hp1.2 b2 hp2.2 b3 hp3.2 hsumB
  exact ⟨rfl, rfl⟩

theorem maxCapSet_mul_le (m n : ℕ) : maxCapSet m * maxCapSet n ≤ maxCapSet (m + n) := by
  obtain ⟨A, hA, hAc⟩ := exists_maxCapSet m
  obtain ⟨B, hB, hBc⟩ := exists_maxCapSet n
  have hcard : ((A ×ˢ B).image (fun p => Fin.append p.1 p.2)).card = A.card * B.card := by
    rw [Finset.card_image_of_injective _ fin_append_injective, Finset.card_product]
  rw [← hAc, ← hBc, ← hcard]
  exact card_le_maxCapSet (isCapSet_product hA hB)

theorem maxCapSet_pow_le (d : ℕ) : ∀ k : ℕ, (maxCapSet d) ^ k ≤ maxCapSet (k * d)
  | 0 => by simpa using one_le_maxCapSet 0
  | k + 1 => by
      rw [Nat.succ_mul, pow_succ]
      exact le_trans (Nat.mul_le_mul_right _ (maxCapSet_pow_le d k)) (maxCapSet_mul_le (k * d) d)

theorem maxCapSet_mono {m n : ℕ} (h : m ≤ n) : maxCapSet m ≤ maxCapSet n := by
  have h1 := maxCapSet_mul_le m (n - m)
  rw [Nat.add_sub_of_le h] at h1
  simpa using le_trans (Nat.mul_le_mul_left _ (one_le_maxCapSet (n - m))) h1

theorem two_le_maxCapSet_one : 2 ≤ maxCapSet 1 := by
  let v0 : Fin 1 → ZMod 3 := fun _ => 0
  let v1 : Fin 1 → ZMod 3 := fun _ => 1
  have hne : v0 ≠ v1 := fun h => by
    have := congrFun h 0
    exact absurd this (by decide)
  have hS : IsCapSet ({v0, v1} : Finset (Fin 1 → ZMod 3)) := by
    intro a ha b hb c hc hsum
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact ⟨rfl, rfl⟩
  simpa [Finset.card_pair hne] using card_le_maxCapSet hS

theorem capSetRates_bddAbove :
    BddAbove {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)} := by
  refine ⟨3, ?_⟩
  rintro x ⟨n, hn, rfl⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)
      ≤ ((3 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast maxCapSet_le_three_pow n) (inv_nonneg.mpr hnpos.le)
    _ = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hnpos.ne', Real.rpow_one]

theorem rate_le_capSetConstant {n : ℕ} (hn : 1 ≤ n) :
    (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹) ≤ capSetConstant :=
  le_csSup capSetRates_bddAbove ⟨n, hn, rfl⟩

theorem two_le_capSetConstant : (2 : ℝ) ≤ capSetConstant := by
  have h1 : (2 : ℝ) ≤ (maxCapSet 1 : ℝ) := by exact_mod_cast two_le_maxCapSet_one
  have h2 : (maxCapSet 1 : ℝ) ≤ capSetConstant := by simpa using rate_le_capSetConstant (n := 1) le_rfl
  exact le_trans h1 h2

theorem exists_Lz_lower {z : ℝ} (hz : 0 < z) (hzlt : z < capSetConstant) :
    ∃ Lz : ℝ, 0 < Lz ∧ ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ) := by
  have hne : {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (maxCapSet n : ℝ) ^ ((n : ℝ)⁻¹)}.Nonempty :=
    ⟨(maxCapSet 1 : ℝ) ^ (((1 : ℕ) : ℝ)⁻¹), 1, le_rfl, rfl⟩
  rcases exists_lt_of_lt_csSup hne hzlt with ⟨x, ⟨d, hd, rfl⟩, hzx⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzd : z ^ d ≤ (maxCapSet d : ℝ) := by
    have hpow := Real.rpow_le_rpow hz.le hzx.le hdpos.le
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hdpos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  have h1le : (1 : ℝ) ≤ max 1 (z ^ d) := le_max_left _ _
  refine ⟨max 1 (z ^ d), lt_of_lt_of_le zero_lt_one h1le, fun g => ?_⟩
  set q := g / d; set r := g % d
  have hg : q * d + r = g := by rw [mul_comm]; exact Nat.div_add_mod g d
  have hr : r < d := Nat.mod_lt g (by omega)
  have h1 : (maxCapSet d : ℝ) ^ q ≤ (maxCapSet g : ℝ) := by
    exact_mod_cast le_trans (maxCapSet_pow_le d q) (maxCapSet_mono (by omega))
  have h2 : z ^ (q * d) ≤ (maxCapSet d : ℝ) ^ q := by
    rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hz.le d) hzd q
  have hzr : z ^ r ≤ max 1 (z ^ d) :=
    if hz1 : 1 ≤ z then le_trans (pow_le_pow_right₀ hz1 hr.le) (le_max_right _ _)
    else le_trans (pow_le_one₀ hz.le (not_le.1 hz1).le) (le_max_left _ _)
  have hmul := mul_le_mul (le_trans h2 h1) hzr (pow_nonneg hz.le r) (Nat.cast_nonneg _)
  rwa [← pow_add, hg, ← div_le_iff₀ (lt_of_lt_of_le zero_lt_one h1le)] at hmul

theorem le_capSetConstant_of_subseq {D : ℕ} (hD : 1 ≤ D) {r c : ℝ} (hc : 0 < c)
    (hevent : ∀ᶠ n : ℕ in Filter.atTop, c * r ^ (D * n) ≤ (maxCapSet (D * n) : ℝ)) :
    r ≤ capSetConstant := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < capSetConstant := lt_of_lt_of_le (by norm_num) two_le_capSetConstant
  have hmul : Filter.Tendsto (fun n : ℕ => D * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by simpa using Nat.mul_le_mul hD hn⟩
  have htend := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hpos).mpr hlt)).comp hmul
  rcases (hevent.and ((htend.eventually_gt_atTop c⁻¹).and (Filter.eventually_ge_atTop 1))).exists with
    ⟨n, hlow, hgt, hn1⟩
  have hDn1 : 1 ≤ D * n := Nat.mul_le_mul hD hn1
  have hDnpos : (0 : ℝ) < ((D * n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupper : (maxCapSet (D * n) : ℝ) ≤ capSetConstant ^ (D * n) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (rate_le_capSetConstant hDn1) hDnpos.le
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hDnpos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  change c⁻¹ < (r / capSetConstant) ^ (D * n) at hgt
  rw [div_pow, lt_div_iff₀ (pow_pos hpos (D * n)), ← mul_lt_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hgt
  linarith

end

section
abbrev Vec7 := Fin 7 → ZMod 3

/-- Two-color slot algebra over `V` parameterized by marked (`ValidA`) and active ordinary (`ValidB`) 7D alphabets. -/
structure TwoColorSlot (ValidA ValidB : Vec7 → Prop) (V : Type) [AddCommGroup V] where
  Rec : Bool → Type
  instFin : ∀ c, Fintype (Rec c)
  instDec : ∀ c, DecidableEq (Rec c)
  IdxA : ∀ c, Rec c → Type
  IdxB : ∀ c, Rec c → Type
  instFinA : ∀ c r, Fintype (IdxA c r)
  instFinB : ∀ c r, Fintype (IdxB c r)
  realize : ∀ c (r : Rec c), (IdxA c r → Vec7) → (IdxB c r → Vec7) → V
  color_excl :
    ∀ (r1 : Rec true) (a1 : IdxA true r1 → Vec7) (b1 : IdxB true r1 → Vec7)
      (r2 : Rec true) (a2 : IdxA true r2 → Vec7) (b2 : IdxB true r2 → Vec7)
      (r3 : Rec false) (a3 : IdxA false r3 → Vec7) (b3 : IdxB false r3 → Vec7),
      (∀ i, ValidA (a1 i)) → (∀ j, ValidB (b1 j)) →
      (∀ i, ValidA (a2 i)) → (∀ j, ValidB (b2 j)) →
      (∀ i, ValidA (a3 i)) → (∀ j, ValidB (b3 j)) →
      realize true r1 a1 b1 + realize true r2 a2 b2 + realize false r3 a3 b3 ≠ 0
  rec_recovery :
    ∀ c (r1 r2 r3 : Rec c)
      (a1 : IdxA c r1 → Vec7) (b1 : IdxB c r1 → Vec7)
      (a2 : IdxA c r2 → Vec7) (b2 : IdxB c r2 → Vec7)
      (a3 : IdxA c r3 → Vec7) (b3 : IdxB c r3 → Vec7),
      (∀ i, ValidA (a1 i)) → (∀ j, ValidB (b1 j)) →
      (∀ i, ValidA (a2 i)) → (∀ j, ValidB (b2 j)) →
      (∀ i, ValidA (a3 i)) → (∀ j, ValidB (b3 j)) →
      realize c r1 a1 b1 + realize c r2 a2 b2 + realize c r3 a3 b3 = 0 →
      ∃ (h12 : r1 = r2) (h13 : r1 = r3),
        (∀ i : IdxA c r1, a1 i + a2 (h12 ▸ i) + a3 (h13 ▸ i) = 0) ∧
        (∀ j : IdxB c r1, b1 j + b2 (h12 ▸ j) + b3 (h13 ▸ j) = 0)

def TwoColorSlot.numA {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (S : TwoColorSlot ValidA ValidB V) (c : Bool) (r : S.Rec c) : ℕ :=
  letI := S.instFinA c r; Fintype.card (S.IdxA c r)

def TwoColorSlot.numB {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (S : TwoColorSlot ValidA ValidB V) (c : Bool) (r : S.Rec c) : ℕ :=
  letI := S.instFinB c r; Fintype.card (S.IdxB c r)

lemma zmod3_add_self_three (x : ZMod 3) : x + x + x = 0 := by fin_cases x <;> decide
lemma zmod3_eq_of_two_add (x y : ZMod 3) (h : x + x + y = 0) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)
lemma vec7_eq_of_two_add (a b : Vec7) (h : a + a + b = 0) : a = b :=
  funext fun i => zmod3_eq_of_two_add (a i) (b i) (congrFun h i)

theorem TwoColorSlot.realize_injective {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (hchar3 : ∀ v : V, v + v + v = 0) (S : TwoColorSlot ValidA ValidB V) (c : Bool)
    (r1 r2 : S.Rec c) (a1 : S.IdxA c r1 → Vec7) (b1 : S.IdxB c r1 → Vec7)
    (a2 : S.IdxA c r2 → Vec7) (b2 : S.IdxB c r2 → Vec7)
    (ha1 : ∀ i, ValidA (a1 i)) (hb1 : ∀ j, ValidB (b1 j))
    (ha2 : ∀ i, ValidA (a2 i)) (hb2 : ∀ j, ValidB (b2 j))
    (heq : S.realize c r1 a1 b1 = S.realize c r2 a2 b2) :
    ∃ (hr : r1 = r2), (∀ i, a1 i = a2 (hr ▸ i)) ∧ (∀ j, b1 j = b2 (hr ▸ j)) := by
  have hsum : S.realize c r1 a1 b1 + S.realize c r1 a1 b1 + S.realize c r2 a2 b2 = 0 := by
    rw [← heq]; exact hchar3 _
  rcases S.rec_recovery c r1 r1 r2 a1 b1 a1 b1 a2 b2 ha1 hb1 ha1 hb1 ha2 hb2 hsum with ⟨_, h12, hA, hB⟩
  exact ⟨h12, fun i => vec7_eq_of_two_add _ _ (hA i), fun j => vec7_eq_of_two_add _ _ (hB j)⟩

lemma TwoColorSlot.no_TTO {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (S : TwoColorSlot ValidA ValidB V) {c1 c2 c3 : Bool}
    (r1 : S.Rec c1) (a1 : S.IdxA c1 r1 → Vec7) (b1 : S.IdxB c1 r1 → Vec7)
    (r2 : S.Rec c2) (a2 : S.IdxA c2 r2 → Vec7) (b2 : S.IdxB c2 r2 → Vec7)
    (r3 : S.Rec c3) (a3 : S.IdxA c3 r3 → Vec7) (b3 : S.IdxB c3 r3 → Vec7)
    (ha1 : ∀ i, ValidA (a1 i)) (hb1 : ∀ j, ValidB (b1 j))
    (ha2 : ∀ i, ValidA (a2 i)) (hb2 : ∀ j, ValidB (b2 j))
    (ha3 : ∀ i, ValidA (a3 i)) (hb3 : ∀ j, ValidB (b3 j))
    (hsum : S.realize c1 r1 a1 b1 + S.realize c2 r2 a2 b2 + S.realize c3 r3 a3 b3 = 0) :
    ¬(c1 = true ∧ c2 = true ∧ c3 = false) ∧
    ¬(c1 = true ∧ c2 = false ∧ c3 = true) ∧
    ¬(c1 = false ∧ c2 = true ∧ c3 = true) := by
  cases c1 <;> cases c2 <;> cases c3 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, not_false_eq_true, and_self, and_true, true_and]
  · intro _; apply S.color_excl r2 a2 b2 r3 a3 b3 r1 a1 b1 ha2 hb2 ha3 hb3 ha1 hb1
    rwa [add_comm (S.realize false r1 a1 b1), add_assoc, add_comm (S.realize false r1 a1 b1), ← add_assoc] at hsum
  · intro _; apply S.color_excl r1 a1 b1 r3 a3 b3 r2 a2 b2 ha1 hb1 ha3 hb3 ha2 hb2
    rwa [add_right_comm] at hsum
  · intro _; exact S.color_excl r1 a1 b1 r2 a2 b2 r3 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 hsum

def TwoColorSlot.mapEquiv {ValidA ValidB : Vec7 → Prop} {V W : Type}
    [AddCommGroup V] [AddCommGroup W] (S : TwoColorSlot ValidA ValidB V) (e : V ≃+ W) :
    TwoColorSlot ValidA ValidB W where
  Rec := S.Rec; instFin := S.instFin; instDec := S.instDec
  IdxA := S.IdxA; IdxB := S.IdxB; instFinA := S.instFinA; instFinB := S.instFinB
  realize := fun c r a b => e (S.realize c r a b)
  color_excl := fun r1 a1 b1 r2 a2 b2 r3 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 h =>
    S.color_excl r1 a1 b1 r2 a2 b2 r3 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3
      (e.map_eq_zero_iff.mp (by simpa [map_add] using h))
  rec_recovery := fun c r1 r2 r3 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 h =>
    S.rec_recovery c r1 r2 r3 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3
      (e.map_eq_zero_iff.mp (by simpa [map_add] using h))

structure GluedBlock (ValidA ValidB : Vec7 → Prop) (V : Type) [AddCommGroup V] where
  Rec : Type
  instFin : Fintype Rec
  instDec : DecidableEq Rec
  IdxA : Rec → Type
  IdxB : Rec → Type
  instFinA : ∀ r, Fintype (IdxA r)
  instFinB : ∀ r, Fintype (IdxB r)
  realize : ∀ (r : Rec), (IdxA r → Vec7) → (IdxB r → Vec7) → V
  recovery :
    ∀ (r1 r2 r3 : Rec) (a1 : IdxA r1 → Vec7) (b1 : IdxB r1 → Vec7)
      (a2 : IdxA r2 → Vec7) (b2 : IdxB r2 → Vec7) (a3 : IdxA r3 → Vec7) (b3 : IdxB r3 → Vec7),
      (∀ i, ValidA (a1 i)) → (∀ j, ValidB (b1 j)) →
      (∀ i, ValidA (a2 i)) → (∀ j, ValidB (b2 j)) →
      (∀ i, ValidA (a3 i)) → (∀ j, ValidB (b3 j)) →
      realize r1 a1 b1 + realize r2 a2 b2 + realize r3 a3 b3 = 0 →
      ∃ (h12 : r1 = r2) (h13 : r1 = r3),
        (∀ i : IdxA r1, a1 i + a2 (h12 ▸ i) + a3 (h13 ▸ i) = 0) ∧
        (∀ j : IdxB r1, b1 j + b2 (h12 ▸ j) + b3 (h13 ▸ j) = 0)

def IsSynchronizingFamily {ι : Type} (W : Type) (word : W → ι → Bool) : Prop :=
  ∀ w1 w2 w3 : W,
    (∀ p : ι,
      ¬(word w1 p = true ∧ word w2 p = true ∧ word w3 p = false) ∧
      ¬(word w1 p = true ∧ word w2 p = false ∧ word w3 p = true) ∧
      ¬(word w1 p = false ∧ word w2 p = true ∧ word w3 p = true)) →
    w1 = w2 ∧ w2 = w3

def slot_glue {ValidA ValidB : Vec7 → Prop} {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ p, AddCommGroup (V p)] (S : ∀ p : ι, TwoColorSlot ValidA ValidB (V p))
    {W : Type} [Fintype W] [DecidableEq W] (word : W → ι → Bool)
    (hsync : IsSynchronizingFamily W word) :
    GluedBlock ValidA ValidB (∀ p : ι, V p) where
  Rec := Σ w : W, ∀ p : ι, (S p).Rec (word w p)
  instFin := by
    haveI : ∀ w : W, Fintype (∀ p : ι, (S p).Rec (word w p)) := fun w =>
      @Pi.instFintype _ _ _ _ (fun p => (S p).instFin (word w p))
    infer_instance
  instDec := by
    haveI : ∀ w : W, DecidableEq (∀ p : ι, (S p).Rec (word w p)) := fun w =>
      @Fintype.decidablePiFintype _ _ (fun p => (S p).instDec (word w p)) _
    infer_instance
  IdxA := fun ⟨w, rs⟩ => Σ p : ι, (S p).IdxA (word w p) (rs p)
  IdxB := fun ⟨w, rs⟩ => Σ p : ι, (S p).IdxB (word w p) (rs p)
  instFinA := fun ⟨w, rs⟩ => by
    letI : ∀ p : ι, Fintype ((S p).IdxA (word w p) (rs p)) := fun p => (S p).instFinA (word w p) (rs p)
    infer_instance
  instFinB := fun ⟨w, rs⟩ => by
    letI : ∀ p : ι, Fintype ((S p).IdxB (word w p) (rs p)) := fun p => (S p).instFinB (word w p) (rs p)
    infer_instance
  realize := fun ⟨w, rs⟩ a b p => (S p).realize (word w p) (rs p) (fun i => a ⟨p, i⟩) (fun j => b ⟨p, j⟩)
  recovery := by
    rintro ⟨w1, rs1⟩ ⟨w2, rs2⟩ ⟨w3, rs3⟩ a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 hsum
    have hnoTTO : ∀ p : ι,
        ¬(word w1 p = true ∧ word w2 p = true ∧ word w3 p = false) ∧
        ¬(word w1 p = true ∧ word w2 p = false ∧ word w3 p = true) ∧
        ¬(word w1 p = false ∧ word w2 p = true ∧ word w3 p = true) := fun p =>
      (S p).no_TTO (rs1 p) _ _ (rs2 p) _ _ (rs3 p) _ _ (fun _ => ha1 _) (fun _ => hb1 _)
        (fun _ => ha2 _) (fun _ => hb2 _) (fun _ => ha3 _) (fun _ => hb3 _)
        (by simpa [Pi.add_apply, Pi.zero_apply] using congrFun hsum p)
    obtain ⟨rfl, rfl⟩ := hsync w1 w2 w3 hnoTTO
    have hrecp : ∀ p : ι, ∃ (hr12 : rs1 p = rs2 p) (hr13 : rs1 p = rs3 p),
        (∀ i, a1 ⟨p, i⟩ + a2 ⟨p, hr12 ▸ i⟩ + a3 ⟨p, hr13 ▸ i⟩ = 0) ∧
        (∀ j, b1 ⟨p, j⟩ + b2 ⟨p, hr12 ▸ j⟩ + b3 ⟨p, hr13 ▸ j⟩ = 0) := fun p =>
      (S p).rec_recovery (word w1 p) (rs1 p) (rs2 p) (rs3 p) _ _ _ _ _ _
        (fun _ => ha1 _) (fun _ => hb1 _) (fun _ => ha2 _) (fun _ => hb2 _) (fun _ => ha3 _) (fun _ => hb3 _)
        (by simpa [Pi.add_apply, Pi.zero_apply] using congrFun hsum p)
    have hrs12 : rs1 = rs2 := funext fun p => (hrecp p).choose
    have hrs13 : rs1 = rs3 := funext fun p => (hrecp p).choose_spec.choose
    subst hrs12; subst hrs13
    exact ⟨rfl, rfl, fun ⟨p, i⟩ => by simpa using (hrecp p).choose_spec.choose_spec.1 i,
      fun ⟨p, j⟩ => by simpa using (hrecp p).choose_spec.choose_spec.2 j⟩

def slot_delete_scalar {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (G : GluedBlock ValidA ValidB (ZMod 3 × V)) (scalarVal : G.Rec → ZMod 3)
    (hscalar : ∀ r a b, (G.realize r a b).1 = scalarVal r)
    (flipT : ∀ r : G.Rec, scalarVal r = 1 →
      Σ' (r' : G.Rec), scalarVal r' = -1 ∧ ∃ (eA : G.IdxA r ≃ G.IdxA r') (eB : G.IdxB r ≃ G.IdxB r'),
        ∀ a b, (G.realize r' (a ∘ eA.symm) (b ∘ eB.symm)).2 = (G.realize r a b).2) :
    TwoColorSlot ValidA ValidB V where
  Rec := fun c => {r : G.Rec // scalarVal r = if c then 1 else 0}
  instFin := fun _ => letI := G.instFin; letI := G.instDec; inferInstance
  instDec := fun _ => letI := G.instDec; inferInstance
  IdxA := fun _ r => G.IdxA r.1
  IdxB := fun _ r => G.IdxB r.1
  instFinA := fun _ r => G.instFinA r.1
  instFinB := fun _ r => G.instFinB r.1
  realize := fun _ r a b => (G.realize r.1 a b).2
  color_excl := by
    intro r1 a1 b1 r2 a2 b2 r3 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 hsum
    rcases flipT r2.1 r2.2 with ⟨r2', hr2', eA, eB, hreal2'⟩
    have hfull : G.realize r1.1 a1 b1 + G.realize r2' (a2 ∘ eA.symm) (b2 ∘ eB.symm) + G.realize r3.1 a3 b3 = 0 := by
      ext
      · simp only [Prod.fst_add, Prod.fst_zero, hscalar, r1.2, hr2', r3.2]
        decide
      · simpa [Prod.snd_add, Prod.snd_zero, hreal2'] using hsum
    rcases G.recovery r1.1 r2' r3.1 a1 b1 (a2 ∘ eA.symm) (b2 ∘ eB.symm) a3 b3
      ha1 hb1 (fun _ => ha2 _) (fun _ => hb2 _) ha3 hb3 hfull with ⟨_, h13, _, _⟩
    have h1 := r1.2; have h3 := r3.2; rw [h13] at h1; rw [h1] at h3
    exact absurd h3 (by decide)
  rec_recovery := fun c r1 r2 r3 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 hsum => by
    have hfull : G.realize r1.1 a1 b1 + G.realize r2.1 a2 b2 + G.realize r3.1 a3 b3 = 0 := by
      ext
      · simp only [Prod.fst_add, Prod.fst_zero, hscalar, r1.2, r2.2, r3.2]
        cases c <;> decide
      · exact hsum
    rcases G.recovery r1.1 r2.1 r3.1 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 hfull with ⟨h12, h13, hA, hB⟩
    have h12' : r1 = r2 := Subtype.ext h12; have h13' : r1 = r3 := Subtype.ext h13
    subst h12'; subst h13'; exact ⟨rfl, rfl, hA, hB⟩

def depth0Slot (ValidA ValidB : Vec7 → Prop) : TwoColorSlot ValidA ValidB (Fin 0 → ZMod 3) where
  Rec := fun c => match c with | false => Unit | true => Empty
  instFin := fun c => by cases c <;> infer_instance
  instDec := fun c => by cases c <;> infer_instance
  IdxA := fun _ _ => Empty; IdxB := fun _ _ => Empty
  instFinA := fun _ _ => inferInstance; instFinB := fun _ _ => inferInstance
  realize := fun _ _ _ _ => 0
  color_excl := fun r1 => Empty.elim r1
  rec_recovery := fun c => match c with
    | false => fun ⟨⟩ ⟨⟩ ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, fun i => Empty.elim i, fun j => Empty.elim j⟩
    | true => fun r1 => Empty.elim r1

def scalarSlot (ValidA ValidB : Vec7 → Prop) : TwoColorSlot ValidA ValidB (ZMod 3) where
  Rec := fun c => match c with | false => Bool | true => Unit
  instFin := fun c => by cases c <;> infer_instance
  instDec := fun c => by cases c <;> infer_instance
  IdxA := fun _ _ => Empty; IdxB := fun _ _ => Empty
  instFinA := fun _ _ => inferInstance; instFinB := fun _ _ => inferInstance
  realize := fun c => match c with | false => fun s _ _ => if s then 1 else -1 | true => fun _ _ _ => 0
  color_excl := fun _ _ _ _ _ _ s _ _ _ _ _ _ _ _ h => by dsimp only at h; cases s <;> exact absurd h (by decide)
  rec_recovery := fun c => match c with
    | false => fun s1 s2 s3 _ _ _ _ _ _ _ _ _ _ _ _ h => by
      dsimp only at h
      cases s1 <;> cases s2 <;> cases s3
      · exact ⟨rfl, rfl, fun i => Empty.elim i, fun j => Empty.elim j⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨rfl, rfl, fun i => Empty.elim i, fun j => Empty.elim j⟩
    | true => fun ⟨⟩ ⟨⟩ ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, fun i => Empty.elim i, fun j => Empty.elim j⟩

def alphabet7DSlot (ValidA ValidB : Vec7 → Prop) (uIso : Fin 64 → Vec7)
    (huIso_inj : Function.Injective uIso) (hdisj : ∀ i v, ValidB v → uIso i ≠ v)
    (hcolor_excl : ∀ m1 m2 u, ValidA m1 → ValidA m2 → ((∃ i, u = uIso i) ∨ ValidB u) → m1 + m2 + u ≠ 0)
    (hiso_line : ∀ i u2 u3, ((∃ j, u2 = uIso j) ∨ ValidB u2) → ((∃ k, u3 = uIso k) ∨ ValidB u3) →
      uIso i + u2 + u3 = 0 → u2 = uIso i ∧ u3 = uIso i) :
    TwoColorSlot ValidA ValidB Vec7 where
  Rec := fun c => match c with | false => Fin 64 ⊕ Unit | true => Unit
  instFin := fun c => by cases c <;> infer_instance
  instDec := fun c => by cases c <;> infer_instance
  IdxA := fun c => match c with | false => fun _ => Empty | true => fun _ => Unit
  IdxB := fun c => match c with | false => (fun r => match r with | Sum.inl _ => Empty | Sum.inr _ => Unit) | true => fun _ => Empty
  instFinA := fun c => match c with | false => fun _ => inferInstance | true => fun _ => inferInstance
  instFinB := fun c => match c with | false => (fun r => match r with | Sum.inl _ => inferInstance | Sum.inr _ => inferInstance) | true => fun _ => inferInstance
  realize := fun c => match c with
    | false => (fun r => match r with | Sum.inl i => fun _ _ => uIso i | Sum.inr _ => fun _ b => b ())
    | true => fun _ a _ => a ()
  color_excl := fun _ a1 _ _ a2 _ r3 _ b3 ha1 _ ha2 _ _ hb3 h => by
    cases r3 with
    | inl i => exact hcolor_excl (a1 ()) (a2 ()) (uIso i) (ha1 ()) (ha2 ()) (Or.inl ⟨i, rfl⟩) h
    | inr _ => exact hcolor_excl (a1 ()) (a2 ()) (b3 ()) (ha1 ()) (ha2 ()) (Or.inr (hb3 ())) h
  rec_recovery := fun c => match c with
    | false => fun r1 r2 r3 a1 b1 a2 b2 a3 b3 _ hb1 _ hb2 _ hb3 h => by
      have hbad1 : ∀ (i : Fin 64) {x y : Vec7}, ((∃ j, x = uIso j) ∨ ValidB x) →
          ((∃ k, y = uIso k) ∨ ValidB y) → uIso i + x + y = 0 → ValidB x → False := fun i {_ _} hx hy hs hBx =>
        hdisj i _ hBx (hiso_line i _ _ hx hy hs).1.symm
      cases r1 with
      | inl i1 => cases r2 with
        | inl i2 => cases r3 with
          | inl i3 =>
            obtain ⟨h2, h3⟩ := hiso_line i1 (uIso i2) (uIso i3) (Or.inl ⟨i2, rfl⟩) (Or.inl ⟨i3, rfl⟩) h
            have hi2 := huIso_inj h2.symm; have hi3 := huIso_inj h3.symm; subst hi2; subst hi3
            exact ⟨rfl, rfl, fun i => Empty.elim i, fun j => Empty.elim j⟩
          | inr _ =>
            have h3 := (hiso_line i1 (uIso i2) (b3 ()) (Or.inl ⟨i2, rfl⟩) (Or.inr (hb3 ())) h).2
            exact absurd h3.symm (hdisj i1 _ (hb3 ()))
        | inr _ => cases r3 with
          | inl i3 => exact absurd h (fun hs => hbad1 i1 (Or.inr (hb2 ())) (Or.inl ⟨i3, rfl⟩) hs (hb2 ()))
          | inr _ => exact absurd h (fun hs => hbad1 i1 (Or.inr (hb2 ())) (Or.inr (hb3 ())) hs (hb2 ()))
      | inr u1 => cases r2 with
        | inl i2 => cases r3 with
          | inl i3 => exact False.elim (hbad1 i2 (Or.inr (hb1 ())) (Or.inl ⟨i3, rfl⟩) (by simpa [add_comm, add_left_comm, add_assoc] using h) (hb1 ()))
          | inr _ => exact False.elim (hbad1 i2 (Or.inr (hb1 ())) (Or.inr (hb3 ())) (by simpa [add_comm, add_left_comm, add_assoc] using h) (hb1 ()))
        | inr u2 => cases r3 with
          | inl i3 => exact False.elim (hbad1 i3 (Or.inr (hb1 ())) (Or.inr (hb2 ())) (by simpa [add_comm, add_left_comm, add_assoc] using h) (hb1 ()))
          | inr u3 => cases u1; cases u2; cases u3; exact ⟨rfl, rfl, fun i => Empty.elim i, fun ⟨⟩ => h⟩
    | true => fun ⟨⟩ ⟨⟩ ⟨⟩ a1 b1 a2 b2 a3 b3 _ _ _ _ _ _ h => ⟨rfl, rfl, fun ⟨⟩ => h, fun j => Empty.elim j⟩

def IsValidOpenCap (ValidA ValidB : Vec7 → Prop) (A B : ℕ)
    (C : Finset ((Fin A → Vec7) × (Fin B → Vec7))) : Prop :=
  (∀ p ∈ C, (∀ i, ValidA (p.1 i)) ∧ (∀ j, ValidB (p.2 j))) ∧
  ∀ p1 ∈ C, ∀ p2 ∈ C, ∀ p3 ∈ C, p1.1 + p2.1 + p3.1 = 0 → p1.2 + p2.2 + p3.2 = 0 → p1 = p2 ∧ p2 = p3

theorem TwoColorSlot.exists_capSet_of_filling {ValidA ValidB : Vec7 → Prop} {d : ℕ}
    (S : TwoColorSlot ValidA ValidB (Fin d → ZMod 3)) (R : Finset (S.Rec false)) (sizeBound : S.Rec false → ℕ)
    (hfill : ∀ r ∈ R, ∃ C : Finset ((Fin (S.numA false r) → Vec7) × (Fin (S.numB false r) → Vec7)),
      IsValidOpenCap ValidA ValidB (S.numA false r) (S.numB false r) C ∧ sizeBound r ≤ C.card) :
    ∃ T : Finset (Fin d → ZMod 3), IsCapSet T ∧ ∑ r ∈ R, sizeBound r ≤ T.card := by
  classical
  have hchar3 : ∀ v : Fin d → ZMod 3, v + v + v = 0 := fun v => funext fun k => zmod3_add_self_three (v k)
  let eA : ∀ r : S.Rec false, S.IdxA false r ≃ Fin (S.numA false r) := fun r => letI := S.instFinA false r; Fintype.equivFin _
  let eB : ∀ r : S.Rec false, S.IdxB false r ≃ Fin (S.numB false r) := fun r => letI := S.instFinB false r; Fintype.equivFin _
  let C : ∀ r : S.Rec false, Finset ((Fin (S.numA false r) → Vec7) × (Fin (S.numB false r) → Vec7)) :=
    fun r => if hr : r ∈ R then (hfill r hr).choose else ∅
  have hC_prop : ∀ r (hr : r ∈ R), IsValidOpenCap ValidA ValidB (S.numA false r) (S.numB false r) (C r) ∧ sizeBound r ≤ (C r).card :=
    fun r hr => by simp only [C, hr, ↓reduceDIte]; exact (hfill r hr).choose_spec
  let phi : ∀ r : S.Rec false, (Fin (S.numA false r) → Vec7) × (Fin (S.numB false r) → Vec7) → (Fin d → ZMod 3) :=
    fun r p => S.realize false r (p.1 ∘ eA r) (p.2 ∘ eB r)
  refine ⟨R.biUnion fun r => (C r).image (phi r), ?_, ?_⟩
  · intro v1 hv1 v2 hv2 v3 hv3 hsum
    rcases Finset.mem_biUnion.mp hv1 with ⟨r1, hr1, hv1'⟩; rcases Finset.mem_image.mp hv1' with ⟨p1, hp1, rfl⟩
    rcases Finset.mem_biUnion.mp hv2 with ⟨r2, hr2, hv2'⟩; rcases Finset.mem_image.mp hv2' with ⟨p2, hp2, rfl⟩
    rcases Finset.mem_biUnion.mp hv3 with ⟨r3, hr3, hv3'⟩; rcases Finset.mem_image.mp hv3' with ⟨p3, hp3, rfl⟩
    have hv1v := (hC_prop r1 hr1).1.1 p1 hp1; have hv2v := (hC_prop r2 hr2).1.1 p2 hp2; have hv3v := (hC_prop r3 hr3).1.1 p3 hp3
    rcases S.rec_recovery false r1 r2 r3 (p1.1 ∘ eA r1) (p1.2 ∘ eB r1) (p2.1 ∘ eA r2) (p2.2 ∘ eB r2)
      (p3.1 ∘ eA r3) (p3.2 ∘ eB r3) (fun _ => hv1v.1 _) (fun _ => hv1v.2 _) (fun _ => hv2v.1 _)
      (fun _ => hv2v.2 _) (fun _ => hv3v.1 _) (fun _ => hv3v.2 _) hsum with ⟨h12, h13, hA, hB⟩
    subst h12; subst h13
    have hsumA : p1.1 + p2.1 + p3.1 = 0 := funext fun k => by simpa [Equiv.apply_symm_apply] using hA ((eA r1).symm k)
    have hsumB : p1.2 + p2.2 + p3.2 = 0 := funext fun k => by simpa [Equiv.apply_symm_apply] using hB ((eB r1).symm k)
    obtain ⟨rfl, rfl⟩ := (hC_prop r1 hr1).1.2 p1 hp1 p2 hp2 p3 hp3 hsumA hsumB; exact ⟨rfl, rfl⟩
  · have hdisj : Set.PairwiseDisjoint (R : Set (S.Rec false)) fun r => (C r).image (phi r) := by
      intro r1 hr1 r2 hr2 hne; rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨p1, hp1, rfl⟩; rcases Finset.mem_image.mp hv2 with ⟨p2, hp2, heq⟩
      have hv1v := (hC_prop r1 hr1).1.1 p1 hp1; have hv2v := (hC_prop r2 hr2).1.1 p2 hp2
      rcases S.realize_injective hchar3 false r1 r2 (p1.1 ∘ eA r1) (p1.2 ∘ eB r1) (p2.1 ∘ eA r2) (p2.2 ∘ eB r2)
        (fun _ => hv1v.1 _) (fun _ => hv1v.2 _) (fun _ => hv2v.1 _) (fun _ => hv2v.2 _) heq.symm with ⟨hr12, _, _⟩
      exact hne hr12
    rw [Finset.card_biUnion hdisj]
    refine Finset.sum_le_sum fun r hr => ?_
    have hinj : Set.InjOn (phi r) (C r : Set _) := fun p1 hp1 p2 hp2 heq => by
      have hv1v := (hC_prop r hr).1.1 p1 hp1; have hv2v := (hC_prop r hr).1.1 p2 hp2
      rcases S.realize_injective hchar3 false r r (p1.1 ∘ eA r) (p1.2 ∘ eB r) (p2.1 ∘ eA r) (p2.2 ∘ eB r)
        (fun _ => hv1v.1 _) (fun _ => hv1v.2 _) (fun _ => hv2v.1 _) (fun _ => hv2v.2 _) heq with ⟨_, hA, hB⟩
      exact Prod.ext (funext fun k => by simpa [Equiv.apply_symm_apply] using hA ((eA r).symm k))
        (funext fun k => by simpa [Equiv.apply_symm_apply] using hB ((eB r).symm k))
    rw [Finset.card_image_of_injOn hinj]; exact (hC_prop r hr).2

end

end C4aCapSet
