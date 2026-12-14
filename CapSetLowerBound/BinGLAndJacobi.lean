module

public import CapSetLowerBound.CapBasicsAndSlots
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Binary Linear Group `BinGL`, Pivot Profiles, and Jacobi Duality

Defines invertible binary matrices (`BinGL`), matrix inversion and reversal-transpose
duality (`dualGL`), column-span pivot profiles (`pivotRows`, `prefixSet`), reduced
basis vectors (`basisVec`), determinant-free Jacobi duality (`jacobi_contiguous_duality`),
and basis-extension counting (`card_fullColRank`, `card_binGL_extensions`).
-/

@[expose] public section

namespace C4aCapSet

section
open scoped Matrix

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a; exact absurd rfl h; exact rfl

lemma zmod2_mul_ne_zero {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  rw [zmod2_eq_one_of_ne_zero ha, zmod2_eq_one_of_ne_zero hb]; decide

abbrev BinGL (b : ℕ) := {V : Matrix (Fin b) (Fin b) (ZMod 2) // Function.Injective V.mulVec}

noncomputable instance instFintypeBinGL (b : ℕ) : Fintype (BinGL b) := by
  classical exact Subtype.fintype _

lemma binGL_nonempty (b : ℕ) : Nonempty (BinGL b) := ⟨⟨1, fun _ _ h => by simpa using h⟩⟩
lemma binGL_bijective {b : ℕ} (V : BinGL b) : Function.Bijective V.1.mulVec := Finite.injective_iff_bijective.mp V.2

noncomputable def binGL_equiv {b : ℕ} (V : BinGL b) : (Fin b → ZMod 2) ≃ₗ[ZMod 2] (Fin b → ZMod 2) :=
  LinearEquiv.ofBijective V.1.mulVecLin (binGL_bijective V)

noncomputable def invMat {b : ℕ} (V : BinGL b) : Matrix (Fin b) (Fin b) (ZMod 2) :=
  LinearMap.toMatrix' (binGL_equiv V).symm.toLinearMap

lemma invMat_mulVec {b : ℕ} (V : BinGL b) (x : Fin b → ZMod 2) : (invMat V).mulVec (V.1.mulVec x) = x := by
  unfold invMat; rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; exact (binGL_equiv V).symm_apply_apply x

lemma mulVec_invMat {b : ℕ} (V : BinGL b) (x : Fin b → ZMod 2) : V.1.mulVec ((invMat V).mulVec x) = x := by
  have h := (binGL_equiv V).apply_symm_apply x; unfold invMat
  rw [← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix']; exact h

lemma invMat_mul {b : ℕ} (V : BinGL b) : invMat V * V.1 = 1 := by
  ext i j; have h := congrFun (invMat_mulVec V (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at h; simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

lemma mul_invMat {b : ℕ} (V : BinGL b) : V.1 * invMat V = 1 := by
  ext i j; have h := congrFun (mulVec_invMat V (Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec] at h; simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

lemma mul_injective {b : ℕ} {A B : Matrix (Fin b) (Fin b) (ZMod 2)}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) : Function.Injective (A * B).mulVec := by
  intro x y h; simp only [← Matrix.mulVec_mulVec] at h; exact hB (hA h)

lemma transpose_injective {b : ℕ} (V : BinGL b) : Function.Injective (V.1)ᵀ.mulVec := by
  intro x y h
  have hmul : (invMat V)ᵀ * (V.1)ᵀ = 1 := by rw [← Matrix.transpose_mul, mul_invMat, Matrix.transpose_one]
  have hx := congrArg (invMat V)ᵀ.mulVec h; simp only [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hx; exact hx

def revPermMat (b : ℕ) : Matrix (Fin b) (Fin b) (ZMod 2) := Matrix.of fun i j => if i = j.rev then 1 else 0

lemma revPermMat_mulVec {b : ℕ} (x : Fin b → ZMod 2) (i : Fin b) : (revPermMat b).mulVec x i = x i.rev := by
  unfold revPermMat Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj; simp [show i ≠ j.rev from fun h => hj (by rw [h, Fin.rev_rev])]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma revPermMat_mul_self (b : ℕ) : revPermMat b * revPermMat b = 1 := by
  ext i j; have h := congrFun (show ((revPermMat b) * (revPermMat b)).mulVec (Pi.single j 1) = Pi.single j 1 by
    funext r; rw [← Matrix.mulVec_mulVec, revPermMat_mulVec, revPermMat_mulVec, Fin.rev_rev]) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

lemma revPermMat_transpose (b : ℕ) : (revPermMat b)ᵀ = revPermMat b := by
  ext i j; simp only [Matrix.transpose_apply, revPermMat, Matrix.of_apply]
  by_cases h : j = i.rev; · subst h; simp
  · simp [h, show i ≠ j.rev from fun he => h (by rw [he, Fin.rev_rev])]

lemma revPermMat_injective (b : ℕ) : Function.Injective (revPermMat b).mulVec := fun x y h => funext fun i => by
  simpa [revPermMat_mulVec] using congrFun h i.rev

noncomputable def dualGL {b : ℕ} (V : BinGL b) : BinGL b :=
  ⟨revPermMat b * (invMat V)ᵀ, mul_injective (revPermMat_injective b) (by
    have hinv : Function.Injective (invMat V).mulVec := fun x y h => by
      have h1 := congrArg V.1.mulVec h; rwa [mulVec_invMat, mulVec_invMat] at h1
    exact transpose_injective ⟨invMat V, hinv⟩)⟩

lemma invMat_unique {b : ℕ} (V : BinGL b) {U : Matrix (Fin b) (Fin b) (ZMod 2)} (h : U * V.1 = 1) : U = invMat V := by
  calc U = U * 1 := (Matrix.mul_one U).symm
    _ = U * (V.1 * invMat V) := by rw [mul_invMat]
    _ = (U * V.1) * invMat V := (Matrix.mul_assoc U V.1 _).symm
    _ = invMat V := by rw [h, Matrix.one_mul]

lemma dualGL_involutive {b : ℕ} (V : BinGL b) : dualGL (dualGL V) = V := by
  apply Subtype.ext
  have hinv_dual : invMat (dualGL V) = (V.1)ᵀ * revPermMat b := by
    symm; apply invMat_unique (dualGL V)
    change ((V.1)ᵀ * revPermMat b) * (revPermMat b * (invMat V)ᵀ) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (revPermMat b), revPermMat_mul_self,
      Matrix.one_mul, ← Matrix.transpose_mul, invMat_mul, Matrix.transpose_one]
  change revPermMat b * (invMat (dualGL V))ᵀ = V.1
  rw [hinv_dual, Matrix.transpose_mul, Matrix.transpose_transpose, revPermMat_transpose,
    ← Matrix.mul_assoc, revPermMat_mul_self, Matrix.one_mul]

lemma dualGL_bijective (b : ℕ) : Function.Bijective (dualGL (b := b)) :=
  Function.Involutive.bijective (fun V => dualGL_involutive V)

def colSpan {b k : ℕ} (M : Matrix (Fin b) (Fin k) (ZMod 2)) (I : Finset (Fin k)) :
    Submodule (ZMod 2) (Fin b → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ c ∈ I, v = fun r => M r c}

lemma mem_colSpan_iff {b k : ℕ} (M : Matrix (Fin b) (Fin k) (ZMod 2)) (I : Finset (Fin k)) (v : Fin b → ZMod 2) :
    v ∈ colSpan M I ↔ ∃ x : Fin k → ZMod 2, (∀ c, c ∉ I → x c = 0) ∧ M.mulVec x = v := by
  constructor
  · intro hv; refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, hcI, rfl⟩
      exact ⟨Pi.single c 1, fun j hj => by simp [show j ≠ c from fun h => hj (h ▸ hcI)], funext fun r => by simp [Matrix.mulVec_single]⟩
    · exact ⟨0, fun _ _ => rfl, by simp⟩
    · rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, fun c hc => by simp [hx c hc, hy c hc], by rw [Matrix.mulVec_add]⟩
    · rintro a _ _ ⟨x, hx, rfl⟩; exact ⟨a • x, fun c hc => by simp [hx c hc], by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    have hsum : M.mulVec x = ∑ c ∈ I, x c • (fun r => M r c) := by
      funext r; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      · intro c _ hc; simp [hx c hc]
    rw [hsum]; exact Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)

lemma colSpan_mono {b k : ℕ} (M : Matrix (Fin b) (Fin k) (ZMod 2)) {I J : Finset (Fin k)} (h : I ⊆ J) :
    colSpan M I ≤ colSpan M J := Submodule.span_mono fun _ ⟨c, hc, hv⟩ => ⟨c, h hc, hv⟩

lemma colSpan_sup {b k : ℕ} (M : Matrix (Fin b) (Fin k) (ZMod 2)) (I J : Finset (Fin k)) :
    colSpan M I ⊔ colSpan M J = colSpan M (I ∪ J) := by
  apply le_antisymm
  · exact sup_le (colSpan_mono M Finset.subset_union_left) (colSpan_mono M Finset.subset_union_right)
  · rw [colSpan, Submodule.span_le]; rintro v ⟨c, hc, rfl⟩
    rcases Finset.mem_union.1 hc with hI | hJ
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨c, hI, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨c, hJ, rfl⟩)

lemma colSpan_inf_of_inj {b k : ℕ} {M : Matrix (Fin b) (Fin k) (ZMod 2)}
    (hinj : Function.Injective M.mulVec) (I J : Finset (Fin k)) : colSpan M I ⊓ colSpan M J = colSpan M (I ∩ J) := by
  apply le_antisymm
  · intro v ⟨hvI, hvJ⟩
    rcases (mem_colSpan_iff M I v).1 hvI with ⟨x, hx, rfl⟩
    rcases (mem_colSpan_iff M J _).1 hvJ with ⟨y, hy, hyx⟩
    have hxy := hinj hyx; rw [← hxy] at hx
    refine (mem_colSpan_iff M (I ∩ J) _).2 ⟨y, fun c hc => ?_, hyx⟩
    rw [Finset.mem_inter, not_and_or] at hc; rcases hc with h1 | h2 <;> [exact hx c h1; exact hy c h2]
  · exact le_inf (colSpan_mono M Finset.inter_subset_left) (colSpan_mono M Finset.inter_subset_right)

noncomputable def pivotRows {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) : Finset (Fin b) := by
  classical exact Finset.univ.filter fun r : Fin b => ∃ v ∈ W, (∀ r' : Fin b, r' < r → v r' = 0) ∧ v r ≠ 0

lemma mem_pivotRows_iff {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) (r : Fin b) :
    r ∈ pivotRows W ↔ ∃ v ∈ W, (∀ r' : Fin b, r' < r → v r' = 0) ∧ v r ≠ 0 := by classical simp [pivotRows]

lemma pivotRows_mono {b : ℕ} {W1 W2 : Submodule (ZMod 2) (Fin b → ZMod 2)} (h : W1 ≤ W2) :
    pivotRows W1 ⊆ pivotRows W2 := fun r hr => by
  rcases (mem_pivotRows_iff W1 r).1 hr with ⟨v, hv, hlt, hne⟩; exact (mem_pivotRows_iff W2 r).2 ⟨v, h hv, hlt, hne⟩

lemma eq_zero_of_eq_zero_on_pivotRows {b : ℕ} {W : Submodule (ZMod 2) (Fin b → ZMod 2)}
    {v : Fin b → ZMod 2} (hv : v ∈ W) (hzero : ∀ r ∈ pivotRows W, v r = 0) : v = 0 := by
  by_contra hne; classical
  let S : Finset (Fin b) := Finset.univ.filter fun r => v r ≠ 0
  have hS : S.Nonempty := by by_contra hemp; apply hne; funext r; by_contra hr; exact hemp ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
  let r0 := S.min' hS
  have hr0_lt : ∀ r' : Fin b, r' < r0 → v r' = 0 := fun r' hlt => by
    by_contra hr'; exact absurd hlt (not_lt.2 (Finset.min'_le S r' (Finset.mem_filter.2 ⟨Finset.mem_univ r', hr'⟩)))
  exact (Finset.mem_filter.1 (Finset.min'_mem S hS)).2 (hzero r0 ((mem_pivotRows_iff W r0).2 ⟨v, hv, hr0_lt, (Finset.mem_filter.1 (Finset.min'_mem S hS)).2⟩))

lemma card_subspace_eq_two_pow_pivotRows {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) :
    letI := Classical.decPred (· ∈ W); Fintype.card W = 2 ^ (pivotRows W).card := by
  classical
  let restr : W → (pivotRows W → ZMod 2) := fun v p => v.1 p.1
  have hrestr_inj : Function.Injective restr := fun u v huv => Subtype.ext (sub_eq_zero.1
    (eq_zero_of_eq_zero_on_pivotRows (W.sub_mem u.2 v.2) fun r hr => sub_eq_zero.2 (congrFun huv ⟨r, hr⟩)))
  have hle : Fintype.card W ≤ 2 ^ (pivotRows W).card := by simpa [Fintype.card_pi, ZMod.card] using Fintype.card_le_of_injective restr hrestr_inj
  choose wit hwit_mem hwit_lt hwit_ne using fun p : pivotRows W => (mem_pivotRows_iff W p.1).1 p.2
  let combo : (pivotRows W → ZMod 2) → W := fun c => ⟨∑ p : pivotRows W, c p • wit p, W.sum_mem fun p _ => W.smul_mem _ (hwit_mem p)⟩
  have hcombo_inj : Function.Injective combo := fun c1 c2 h => by
    by_contra hne
    let D : Finset (Fin b) := (pivotRows W).filter fun r => ∃ hr : r ∈ pivotRows W, c1 ⟨r, hr⟩ ≠ c2 ⟨r, hr⟩
    have hD : D.Nonempty := by by_contra hemp; apply hne; funext p; by_contra hp; exact hemp ⟨p.1, Finset.mem_filter.2 ⟨p.2, p.2, hp⟩⟩
    let r0 := D.min' hD; rcases (Finset.mem_filter.1 (Finset.min'_mem D hD)).2 with ⟨hr0P, hcne⟩
    have hsum_eq : (∑ p : pivotRows W, (c1 p - c2 p) • wit p) r0 = 0 := by
      have hsub : (combo c1).1 - (combo c2).1 = 0 := sub_eq_zero.2 (congrArg Subtype.val h)
      dsimp only [combo] at hsub
      simpa [Finset.sum_sub_distrib, sub_smul] using congrFun hsub r0
    have hsingle : (∑ p : pivotRows W, (c1 p - c2 p) • wit p) r0 = (c1 ⟨r0, hr0P⟩ - c2 ⟨r0, hr0P⟩) * wit ⟨r0, hr0P⟩ r0 := by
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨r0, hr0P⟩]
      · simp
      · intro p _ hpne; by_cases hlt : p.1 < r0
        · have hceq : c1 p = c2 p := by by_contra hcd; exact absurd hlt (not_lt.2 (Finset.min'_le D p.1 (Finset.mem_filter.2 ⟨p.2, p.2, hcd⟩)))
          simp [hceq]
        · simp [hwit_lt p r0 (lt_of_le_of_ne (not_lt.1 hlt) (fun he => hpne (Subtype.ext he.symm)))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle] at hsum_eq
    exact zmod2_mul_ne_zero (sub_ne_zero.2 hcne) (hwit_ne ⟨r0, hr0P⟩) hsum_eq
  have hge : 2 ^ (pivotRows W).card ≤ Fintype.card W := by simpa [Fintype.card_pi, ZMod.card] using Fintype.card_le_of_injective combo hcombo_inj
  exact le_antisymm hle hge

lemma existsUnique_basisVec {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) {p : Fin b} (_hp : p ∈ pivotRows W) :
    ∃! v : Fin b → ZMod 2, v ∈ W ∧ (∀ q ∈ pivotRows W, v q = if q = p then 1 else 0) := by
  classical
  let restr : W → (pivotRows W → ZMod 2) := fun v q => v.1 q.1
  have hrestr_inj : Function.Injective restr := fun u v huv => Subtype.ext (sub_eq_zero.1
    (eq_zero_of_eq_zero_on_pivotRows (W.sub_mem u.2 v.2) fun r hr => sub_eq_zero.2 (congrFun huv ⟨r, hr⟩)))
  have hcard : Fintype.card W = Fintype.card (pivotRows W → ZMod 2) := by
    rw [card_subspace_eq_two_pow_pivotRows W]; simp [Fintype.card_pi, ZMod.card]
  rcases ((Fintype.bijective_iff_injective_and_card restr).2 ⟨hrestr_inj, hcard⟩).2
      (fun q : pivotRows W => if q.1 = p then (1 : ZMod 2) else 0) with ⟨⟨v, hvW⟩, hveq⟩
  refine ⟨v, ⟨hvW, fun q hq => congrFun hveq ⟨q, hq⟩⟩, ?_⟩
  rintro w ⟨hwW, hweq⟩; exact sub_eq_zero.1 (eq_zero_of_eq_zero_on_pivotRows (W.sub_mem hwW hvW) fun q hq => by
    have h1 := hweq q hq; have h2 : v q = if q = p then 1 else 0 := congrFun hveq ⟨q, hq⟩; simp [h1, h2])

noncomputable def basisVec {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) (p : Fin b) : Fin b → ZMod 2 := by
  classical exact if hp : p ∈ pivotRows W then (existsUnique_basisVec W hp).choose else 0

lemma basisVec_mem {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) {p : Fin b} (hp : p ∈ pivotRows W) :
    basisVec W p ∈ W := by classical unfold basisVec; simp only [hp, ↓reduceDIte]; exact (existsUnique_basisVec W hp).choose_spec.1.1

lemma basisVec_apply {b : ℕ} (W : Submodule (ZMod 2) (Fin b → ZMod 2)) {p : Fin b} (hp : p ∈ pivotRows W)
    {q : Fin b} (hq : q ∈ pivotRows W) : basisVec W p q = if q = p then 1 else 0 := by
  classical unfold basisVec; simp only [hp, ↓reduceDIte]; exact (existsUnique_basisVec W hp).choose_spec.1.2 q hq

lemma card_colSpan_of_inj {b k : ℕ} {M : Matrix (Fin b) (Fin k) (ZMod 2)} (hinj : Function.Injective M.mulVec)
    (I : Finset (Fin k)) : letI := Classical.decPred (· ∈ colSpan M I); Fintype.card (colSpan M I) = 2 ^ I.card := by
  classical
  let f : (I → ZMod 2) → colSpan M I := fun x =>
    let xfull : Fin k → ZMod 2 := fun c => if hc : c ∈ I then x ⟨c, hc⟩ else 0
    ⟨M.mulVec xfull, (mem_colSpan_iff M I _).2 ⟨xfull, fun c hc => by simp [xfull, hc], rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y h => funext fun c => by simpa [f, c.2] using congrFun (hinj (congrArg Subtype.val h)) c.1, ?_⟩
    rintro ⟨v, hv⟩; rcases (mem_colSpan_iff M I v).1 hv with ⟨x, hx, rfl⟩
    refine ⟨fun c => x c.1, Subtype.ext (by dsimp only [f]; congr 1; funext c; by_cases hc : c ∈ I <;> simp [hc, hx])⟩
  rw [← Fintype.card_of_bijective hf_bij]; simp [Fintype.card_pi, ZMod.card]

lemma card_pivotRows_colSpan {b k : ℕ} {M : Matrix (Fin b) (Fin k) (ZMod 2)}
    (hinj : Function.Injective M.mulVec) (I : Finset (Fin k)) : (pivotRows (colSpan M I)).card = I.card := by
  classical exact Nat.pow_right_injective (by omega) ((card_subspace_eq_two_pow_pivotRows (colSpan M I)).symm.trans (card_colSpan_of_inj hinj I))

def prefixSet (b k : ℕ) : Finset (Fin b) := Finset.univ.filter fun r : Fin b => r.val < k

lemma card_prefixSet {b k : ℕ} (hk : k ≤ b) : (prefixSet b k).card = k := by
  unfold prefixSet
  have hbij : Finset.univ.filter (fun r : Fin b => r.val < k) =
      (Finset.range k).attach.image (fun j => (⟨j.1, lt_of_lt_of_le (Finset.mem_range.1 j.2) hk⟩ : Fin b)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun hr => ⟨⟨r.val, Finset.mem_range.2 hr⟩, rfl⟩, fun ⟨⟨j, hj⟩, heq⟩ => heq ▸ Finset.mem_range.1 hj⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]

lemma pivotRows_eq_prefixSet_iff {b : ℕ} (V : BinGL b) (X : Finset (Fin b)) :
    pivotRows (colSpan V.1 X) = prefixSet b X.card ↔
      ∀ v ∈ colSpan V.1 X, (∀ r : Fin b, r.val < X.card → v r = 0) → v = 0 := by
  have hk : X.card ≤ b := by simpa using Finset.card_le_univ X
  have hc1 := card_pivotRows_colSpan V.2 X; have hc2 := card_prefixSet hk
  refine ⟨fun heq v hv hlt => eq_zero_of_eq_zero_on_pivotRows hv fun r hr =>
    hlt r (by rw [heq, prefixSet] at hr; exact (Finset.mem_filter.1 hr).2), fun hinj => ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro r hr; rcases (mem_pivotRows_iff _ r).1 hr with ⟨v, hv, hlt, hne⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ r, ?_⟩; by_contra hge; push Not at hge
    exact hne (by simp [hinj v hv fun r' hr' => hlt r' (Fin.lt_def.2 (lt_of_lt_of_le hr' hge))])
  · omega

theorem jacobi_contiguous_duality {b : ℕ} (V : BinGL b) (X : Finset (Fin b)) :
    pivotRows (colSpan V.1 X) = prefixSet b X.card ↔
      pivotRows (colSpan (dualGL V).1 Xᶜ) = prefixSet b Xᶜ.card := by
  have one_dir : ∀ (U : BinGL b) (S : Finset (Fin b)),
      pivotRows (colSpan U.1 S) = prefixSet b S.card → pivotRows (colSpan (dualGL U).1 Sᶜ) = prefixSet b Sᶜ.card := by
    intro U S hU; rw [pivotRows_eq_prefixSet_iff]; intro w hwW hw0
    rcases (mem_colSpan_iff (dualGL U).1 Sᶜ w).1 hwW with ⟨x, hx, rfl⟩
    have hCard : S.card + Sᶜ.card = b := by simp
    have hyt : ∀ r : Fin b, S.card ≤ r.val → ((invMat U)ᵀ.mulVec x) r = 0 := fun r hr => by
      have h0 := hw0 r.rev (by simp [Fin.val_rev]; omega)
      change ((revPermMat b * (invMat U)ᵀ).mulVec x) r.rev = 0 at h0
      rwa [← Matrix.mulVec_mulVec, revPermMat_mulVec, Fin.rev_rev] at h0
    let y : Fin b → ZMod 2 := (invMat U)ᵀ.mulVec x
    have hUy : (U.1)ᵀ.mulVec y = x := by
      change (U.1)ᵀ.mulVec ((invMat U)ᵀ.mulVec x) = x
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, invMat_mul, Matrix.transpose_one, Matrix.one_mulVec]
    have hy_all : y = 0 := funext fun r => by
      by_cases hr : r.val < S.card
      · have hrP : r ∈ pivotRows (colSpan U.1 S) := by rw [hU, prefixSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩
        let v := basisVec (colSpan U.1 S) r
        rcases (mem_colSpan_iff U.1 S v).1 (basisVec_mem _ hrP) with ⟨z, hz, hzv⟩
        have hdot_adj : dotProduct (U.1.mulVec z) y = dotProduct z ((U.1)ᵀ.mulVec y) := by
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Matrix.transpose_apply]; ring
        have hdot0 : dotProduct v y = 0 := by
          rw [← hzv, hdot_adj, hUy]; apply Finset.sum_eq_zero; intro c _
          by_cases hc : c ∈ S <;> [simp [hx c (by simpa using hc)]; simp [hz c hc]]
        have hdot_eq : dotProduct v y = y r := by
          unfold dotProduct; rw [Finset.sum_eq_single r]
          · simp [show v r = 1 by simpa using basisVec_apply _ hrP hrP]
          · intro q _ hqr; by_cases hq : q.val < S.card
            · have hqP : q ∈ pivotRows (colSpan U.1 S) := by rw [hU, prefixSet]; exact Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩
              have hvq : v q = 0 := by simpa [hqr] using basisVec_apply _ hrP hqP
              simp [hvq]
            · have hyq : y q = 0 := hyt q (not_lt.1 hq)
              simp [hyq]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hdot_eq.symm.trans hdot0
      · exact hyt r (not_lt.1 hr)
    rw [show x = 0 by rw [← hUy, hy_all, Matrix.mulVec_zero], Matrix.mulVec_zero]
  exact ⟨one_dir V X, fun h => by have := one_dir (dualGL V) Xᶜ h; simpa [dualGL_involutive] using this⟩

abbrev FullColRank (b k : ℕ) := {M : Matrix (Fin b) (Fin k) (ZMod 2) // Function.Injective M.mulVec}

noncomputable instance instFintypeFullColRank (b k : ℕ) : Fintype (FullColRank b k) := by
  classical exact Subtype.fintype _

def fullRankCount (b k : ℕ) : ℕ := ∏ j : Fin k, (2 ^ b - 2 ^ j.val)
lemma fullRankCount_succ (b k : ℕ) : fullRankCount b (k + 1) = fullRankCount b k * (2 ^ b - 2 ^ k) := by
  unfold fullRankCount; rw [Fin.prod_univ_castSucc]; rfl

private def matSplitInit {b k : ℕ} (M : Matrix (Fin b) (Fin (k + 1)) (ZMod 2)) : Matrix (Fin b) (Fin k) (ZMod 2) :=
  Matrix.of fun r j => M r j.castSucc

private def matSplitLast {b k : ℕ} (M : Matrix (Fin b) (Fin (k + 1)) (ZMod 2)) : Fin b → ZMod 2 :=
  fun r => M r (Fin.last k)

private def matJoinCol {b k : ℕ} (M0 : Matrix (Fin b) (Fin k) (ZMod 2)) (c : Fin b → ZMod 2) :
    Matrix (Fin b) (Fin (k + 1)) (ZMod 2) := Matrix.of fun r => Fin.snoc (M0 r) (c r)

private lemma matJoinCol_split {b k : ℕ} (M : Matrix (Fin b) (Fin (k + 1)) (ZMod 2)) :
    matJoinCol (matSplitInit M) (matSplitLast M) = M := by
  ext r j; refine Fin.lastCases ?_ ?_ j <;> simp [matJoinCol, matSplitInit, matSplitLast]

private lemma splitInit_matJoinCol {b k : ℕ} (M0 : Matrix (Fin b) (Fin k) (ZMod 2)) (c : Fin b → ZMod 2) :
    matSplitInit (matJoinCol M0 c) = M0 := Matrix.ext fun _ _ => by simp [matSplitInit, matJoinCol]

private lemma splitLast_matJoinCol {b k : ℕ} (M0 : Matrix (Fin b) (Fin k) (ZMod 2)) (c : Fin b → ZMod 2) :
    matSplitLast (matJoinCol M0 c) = c := funext fun _ => by simp [matSplitLast, matJoinCol]

private lemma mulVec_matJoinCol {b k : ℕ} (M0 : Matrix (Fin b) (Fin k) (ZMod 2)) (c : Fin b → ZMod 2)
    (x : Fin (k + 1) → ZMod 2) :
    (matJoinCol M0 c).mulVec x = M0.mulVec (fun j => x j.castSucc) + x (Fin.last k) • c := by
  funext r; simp only [Matrix.mulVec, dotProduct, matJoinCol, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

private lemma injective_matJoinCol_iff {b k : ℕ} (M0 : Matrix (Fin b) (Fin k) (ZMod 2)) (c : Fin b → ZMod 2) :
    Function.Injective (matJoinCol M0 c).mulVec ↔ Function.Injective M0.mulVec ∧ c ∉ colSpan M0 Finset.univ := by
  constructor
  · intro hinj; refine ⟨fun x y hxy => ?_, fun hc => ?_⟩
    · have heq := hinj (show (matJoinCol M0 c).mulVec (Fin.snoc x 0) = (matJoinCol M0 c).mulVec (Fin.snoc y 0) by
        rw [mulVec_matJoinCol, mulVec_matJoinCol]; simp [hxy])
      funext j; simpa using congrFun heq j.castSucc
    · rcases (mem_colSpan_iff M0 Finset.univ c).1 hc with ⟨x, _, hxc⟩
      have h0 : (matJoinCol M0 c).mulVec (Fin.snoc x 1) = (matJoinCol M0 c).mulVec 0 := by
        rw [mulVec_matJoinCol, Matrix.mulVec_zero]; simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, hxc]
        funext r; exact CharTwo.add_self_eq_zero (c r)
      have hlast := congrFun (hinj h0) (Fin.last k); simp at hlast
  · rintro ⟨hinj0, hcnot⟩ x y hxy
    have hdiff : (matJoinCol M0 c).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [mulVec_matJoinCol] at hdiff
    have hlast0 : (x - y) (Fin.last k) = 0 := by
      by_contra hne; rw [zmod2_eq_one_of_ne_zero hne, one_smul] at hdiff
      exact hcnot ((mem_colSpan_iff M0 Finset.univ c).2 ⟨fun j => (x - y) j.castSucc, by simp,
        funext fun r => CharTwo.add_eq_zero.1 (congrFun hdiff r)⟩)
    rw [hlast0, zero_smul, add_zero] at hdiff
    have hinit0 : (fun j : Fin k => (x - y) j.castSucc) = 0 := hinj0 (hdiff.trans (Eq.symm (Matrix.mulVec_zero M0)))
    funext i; exact Fin.lastCases (sub_eq_zero.1 hlast0) (fun j => sub_eq_zero.1 (congrFun hinit0 j)) i

private lemma card_col_compl_colSpan {b k : ℕ} (M0 : FullColRank b k)
    [Fintype {c : Fin b → ZMod 2 // c ∉ colSpan M0.1 Finset.univ}] :
    Fintype.card {c : Fin b → ZMod 2 // c ∉ colSpan M0.1 Finset.univ} = 2 ^ b - 2 ^ k := by
  classical
  have htot : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by simp [Fintype.card_pi, ZMod.card]
  have hspan : Fintype.card (colSpan M0.1 Finset.univ) = 2 ^ k := by simpa using card_colSpan_of_inj M0.2 Finset.univ
  have hcomp := Fintype.card_subtype_compl (fun c : Fin b → ZMod 2 => c ∈ colSpan M0.1 Finset.univ)
  rw [htot, hspan] at hcomp; exact (Fintype.card_congr (Equiv.refl _)).trans hcomp

theorem card_fullColRank (b k : ℕ) : Fintype.card (FullColRank b k) = fullRankCount b k := by
  classical
  induction k with
  | zero =>
    unfold fullRankCount; simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hU : Unique (FullColRank b 0) :=
      ⟨⟨⟨Matrix.of fun _ j => Fin.elim0 j, fun _ _ _ => funext fun j => Fin.elim0 j⟩⟩,
        fun ⟨_, _⟩ => Subtype.ext (Matrix.ext fun _ j => Fin.elim0 j)⟩
    exact @Fintype.card_unique _ hU _
  | succ k ih =>
    rw [fullRankCount_succ, ← ih]
    let e : FullColRank b (k + 1) ≃ Σ M0 : FullColRank b k, {c : Fin b → ZMod 2 // c ∉ colSpan M0.1 Finset.univ} :=
      { toFun := fun ⟨M, hM⟩ =>
          have hp := (injective_matJoinCol_iff (matSplitInit M) (matSplitLast M)).1 (by rw [matJoinCol_split]; exact hM)
          ⟨⟨matSplitInit M, hp.1⟩, ⟨matSplitLast M, hp.2⟩⟩
        invFun := fun ⟨⟨M0, hM0⟩, ⟨c, hc⟩⟩ => ⟨matJoinCol M0 c, (injective_matJoinCol_iff M0 c).2 ⟨hM0, hc⟩⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (matJoinCol_split M)
        right_inv := fun ⟨⟨M0, _⟩, ⟨c, _⟩⟩ => by
          dsimp only; refine Sigma.ext (Subtype.ext (splitInit_matJoinCol M0 c)) ?_
          exact (Subtype.heq_iff_coe_eq (fun _ => by simp only [splitInit_matJoinCol])).2 (splitLast_matJoinCol M0 c) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    simp_rw [card_col_compl_colSpan]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]

lemma card_binGL (b : ℕ) : Fintype.card (BinGL b) = fullRankCount b b := card_fullColRank b b

theorem card_binGL_extensions {b k : ℕ} (hk : k ≤ b) (M0 : FullColRank b k) :
    letI := Classical.decPred (fun V : BinGL b => ∀ r (j : Fin k), V.1 r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = M0.1 r j)
    Fintype.card {V : BinGL b // ∀ r (j : Fin k), V.1 r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = M0.1 r j} *
      fullRankCount b k = fullRankCount b b := by
  classical
  suffices hmain : ∀ (m : ℕ) (hkm : k ≤ m) (hmb : m ≤ b),
      Fintype.card {M : FullColRank b m // ∀ r (j : Fin k), M.1 r ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ = M0.1 r j} *
        fullRankCount b k = fullRankCount b m by convert hmain b hk (le_refl b)
  intro m hkm hmb
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    have hU : Unique {M : FullColRank b 0 // ∀ r (j : Fin 0), M.1 r ⟨j.val, j.isLt⟩ = M0.1 r j} :=
      ⟨⟨⟨M0, fun _ j => Fin.elim0 j⟩⟩, fun ⟨⟨_, _⟩, _⟩ => Subtype.ext (Subtype.ext (Matrix.ext fun _ j => Fin.elim0 j))⟩
    rw [@Fintype.card_unique _ hU _]; simp [fullRankCount]
  | succ m ih =>
    by_cases hkeq : k = m + 1
    · subst hkeq
      have hU : Unique {M : FullColRank b (m + 1) // ∀ r (j : Fin (m + 1)), M.1 r ⟨j.val, j.isLt⟩ = M0.1 r j} :=
        ⟨⟨⟨M0, fun _ _ => rfl⟩⟩, fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Subtype.ext (Matrix.ext fun r j => h r j))⟩
      rw [@Fintype.card_unique _ hU _, one_mul]
    · have hkm' : k ≤ m := by omega
      have hmb' : m ≤ b := by omega
      let ExtM := {M : FullColRank b m // ∀ r (j : Fin k), M.1 r ⟨j.val, lt_of_lt_of_le j.isLt hkm'⟩ = M0.1 r j}
      let e : {M : FullColRank b (m + 1) // ∀ r (j : Fin k), M.1 r ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ = M0.1 r j} ≃
          Σ M1 : ExtM, {c : Fin b → ZMod 2 // c ∉ colSpan M1.1.1 Finset.univ} :=
        { toFun := fun ⟨⟨M, hM⟩, hpre⟩ =>
            have hp := (injective_matJoinCol_iff (matSplitInit M) (matSplitLast M)).1 (by rw [matJoinCol_split]; exact hM)
            ⟨⟨⟨matSplitInit M, hp.1⟩, fun r j => hpre r j⟩, ⟨matSplitLast M, hp.2⟩⟩
          invFun := fun ⟨⟨⟨M1, hM1⟩, hpre⟩, ⟨c, hc⟩⟩ =>
            ⟨⟨matJoinCol M1 c, (injective_matJoinCol_iff M1 c).2 ⟨hM1, hc⟩⟩, fun r j => by
              have hcast : (⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ : Fin (m + 1)) =
                  (⟨j.val, lt_of_lt_of_le j.isLt hkm'⟩ : Fin m).castSucc := rfl
              simp only [matJoinCol, Matrix.of_apply, hcast, Fin.snoc_castSucc]; exact hpre r j⟩
          left_inv := fun ⟨⟨M, _⟩, _⟩ => Subtype.ext (Subtype.ext (matJoinCol_split M))
          right_inv := fun ⟨⟨⟨M1, _⟩, _⟩, ⟨c, _⟩⟩ => by
            dsimp only; refine Sigma.ext (Subtype.ext (Subtype.ext (splitInit_matJoinCol M1 c))) ?_
            exact (Subtype.heq_iff_coe_eq (fun _ => by simp only [splitInit_matJoinCol])).2 (splitLast_matJoinCol M1 c) }
      have hcard_e : Fintype.card {M : FullColRank b (m + 1) // ∀ r (j : Fin k), M.1 r ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩ = M0.1 r j} =
          Fintype.card ExtM * (2 ^ b - 2 ^ m) := by
        rw [Fintype.card_congr e, Fintype.card_sigma]
        simp_rw [card_col_compl_colSpan]
        simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [hcard_e, mul_right_comm, ih hkm' hmb', fullRankCount_succ]

end

end C4aCapSet
