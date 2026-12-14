module

public import CapSetLowerBound.NodeRecoveryAndAllNZ

@[expose] public section

namespace C4aCapSet

section
/-! ### Pointwise One-Zero Acceptance Rate `η_opt1` & Subspace Orthogonal Complement -/

/-- Analytic pointwise one-zero acceptance probability lower bound `η_opt1 = 313456390457 / 10^12`. -/
noncomputable def etaOpt1 : ℝ := 313456390457 / 1000000000000

/-- Dot-product linear functional `x ↦ a ⬝ x` on `Fin s → ZMod 2`. -/
def dotLin {s : ℕ} (a : Fin s → ZMod 2) : (Fin s → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := dotProduct a x
  map_add' x y := dotProduct_add a x y
  map_smul' c x := by simp [dotProduct_smul]

/-- Orthogonal complement `K^⊥ = {a | ∀ x ∈ K, a ⬝ x = 0}` in `Fin s → ZMod 2`. -/
def perpSubspace {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    Submodule (ZMod 2) (Fin s → ZMod 2) where
  carrier := {a | ∀ x ∈ K, dotProduct a x = 0}
  add_mem' ha hb x hx := by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := by simp
  smul_mem' c a ha x hx := by rw [smul_dotProduct, ha x hx, smul_zero]

lemma mem_perpSubspace_iff {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (a : Fin s → ZMod 2) : a ∈ perpSubspace K ↔ ∀ x ∈ K, dotProduct a x = 0 := Iff.rfl

/-- Every `x ∈ K` expands uniquely in `basisVec K p` over `p ∈ pivotRows K`. -/
lemma eq_sum_basisVec {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    {x : Fin s → ZMod 2} (hx : x ∈ K) :
    x = ∑ p ∈ pivotRows K, x p • basisVec K p := by
  have hmem : x - ∑ p ∈ pivotRows K, x p • basisVec K p ∈ K :=
    K.sub_mem hx (K.sum_mem fun p hp => K.smul_mem _ (basisVec_mem K hp))
  refine sub_eq_zero.1 (eq_zero_of_eq_zero_on_pivotRows hmem fun q hq => ?_)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · have hqq : basisVec K q q = 1 := by simpa using basisVec_apply K hq hq
    rw [hqq, mul_one, sub_self]
  · intro p hp hne
    have hqp : basisVec K p q = 0 := by simpa [hne.symm] using basisVec_apply K hp hq
    rw [hqp, mul_zero]
  · intro h; exact absurd hq h

/-- Exact cardinality of `perpSubspace K`: `|K^⊥| = 2 ^ (s - |pivotRows K|)`. -/
lemma card_perpSubspace {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2)) :
    letI := Classical.decPred (· ∈ perpSubspace K)
    Fintype.card (perpSubspace K) = 2 ^ (s - (pivotRows K).card) := by
  classical
  let P := pivotRows K
  let PC : Finset (Fin s) := Pᶜ
  let e : perpSubspace K ≃ ({q : Fin s // q ∈ PC} → ZMod 2) :=
    { toFun := fun a q => a.1 q.1
      invFun := fun f =>
        let a : Fin s → ZMod 2 := fun r =>
          if hr : r ∈ P then ∑ q : {q : Fin s // q ∈ PC}, f q * basisVec K r q.1
          else f ⟨r, Finset.mem_compl.2 hr⟩
        have ha : a ∈ perpSubspace K := by
          intro x hx
          rw [eq_sum_basisVec K hx, dotProduct_sum]
          refine Finset.sum_eq_zero fun p hp => ?_
          rw [dotProduct_smul, smul_eq_mul]
          suffices h0 : dotProduct a (basisVec K p) = 0 by rw [h0, mul_zero]
          unfold dotProduct
          rw [← Finset.sum_add_sum_compl P]
          have h1 : ∑ r ∈ P, a r * basisVec K p r = a p := by
            rw [Finset.sum_eq_single p]
            · have hpp : basisVec K p p = 1 := by simpa using basisVec_apply K hp hp
              rw [hpp, mul_one]
            · intro r hr hne
              have hrp : basisVec K p r = 0 := by simpa [hne] using basisVec_apply K hp hr
              rw [hrp, mul_zero]
            · intro h; exact absurd hp h
          have h2 : ∑ r ∈ Pᶜ, a r * basisVec K p r = a p := by
            have h1' : a p = ∑ q : {q : Fin s // q ∈ PC}, f q * basisVec K p q.1 := by
              change (if hr : p ∈ P then ∑ q : {q : Fin s // q ∈ PC}, f q * basisVec K p q.1
                else f ⟨p, Finset.mem_compl.2 hr⟩) = _
              split_ifs
              · rfl
              · contradiction
            rw [h1', ← Finset.sum_coe_sort PC]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hqn : q.1 ∉ P := Finset.mem_compl.1 q.2
            have haq : a q.1 = f q := by
              change (if hr : q.1 ∈ P then _ else f ⟨q.1, Finset.mem_compl.2 hr⟩) = f q
              simp only [hqn, ↓reduceDIte]
            rw [haq]
          rw [h1, h2]; exact CharTwo.add_self_eq_zero _
        ⟨a, ha⟩
      left_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext; funext r
        dsimp only
        by_cases hr : r ∈ P
        · simp only [hr, ↓reduceDIte]
          have h0 : dotProduct a (basisVec K r) = 0 := ha _ (basisVec_mem K hr)
          unfold dotProduct at h0
          rw [← Finset.sum_add_sum_compl P] at h0
          have h1 : ∑ i ∈ P, a i * basisVec K r i = a r := by
            rw [Finset.sum_eq_single r]
            · have hrr : basisVec K r r = 1 := by simpa using basisVec_apply K hr hr
              rw [hrr, mul_one]
            · intro i hi hne
              have hir : basisVec K r i = 0 := by simpa [hne] using basisVec_apply K hr hi
              rw [hir, mul_zero]
            · intro h; exact absurd hr h
          rw [h1] at h0
          have heq := CharTwo.add_eq_zero.1 h0
          rw [heq]; exact Finset.sum_coe_sort PC (fun i => a i * basisVec K r i)
        · simp [hr]
      right_inv := fun f => by
        funext q
        have hqn : q.1 ∉ P := Finset.mem_compl.1 q.2
        simp [hqn] }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hc : PC.card = s - P.card := by simp [PC, Finset.card_compl, Fintype.card_fin]
  rw [hc]

/-- If `a ∉ K^⊥`, intersecting `K` with `ker(dotLin a)` reduces `|pivotRows|` by exactly `1`. -/
lemma card_ker_hyperplane {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    {a : Fin s → ZMod 2} (ha : a ∉ perpSubspace K) :
    (pivotRows (K ⊓ LinearMap.ker (dotLin a))).card + 1 = (pivotRows K).card := by
  classical
  have hex : ∃ u ∈ K, dotProduct a u = 1 := by
    by_contra hno; push Not at hno
    apply ha; intro x hx
    rcases zmod2_cases (dotProduct a x) with h0 | h1
    · exact h0
    · exact absurd h1 (hno x hx)
  rcases hex with ⟨u, huK, hu1⟩
  let H := K ⊓ LinearMap.ker (dotLin a)
  let e : H × ZMod 2 ≃ K :=
    { toFun := fun ⟨v, b⟩ => ⟨v.1 + b • u, K.add_mem v.2.1 (K.smul_mem b huK)⟩
      invFun := fun x =>
        let b := dotProduct a x.1
        have hmem : x.1 + b • u ∈ H := by
          refine ⟨K.add_mem x.2 (K.smul_mem b huK), ?_⟩
          change dotProduct a (x.1 + b • u) = 0
          rw [dotProduct_add, dotProduct_smul, hu1, smul_eq_mul, mul_one]
          exact CharTwo.add_self_eq_zero b
        (⟨x.1 + b • u, hmem⟩, b)
      left_inv := fun ⟨⟨v, hv⟩, b⟩ => by
        have hv0 : dotProduct a v = 0 := hv.2
        have hdot : dotProduct a (v + b • u) = b := by
          rw [dotProduct_add, dotProduct_smul, hv0, hu1, zero_add, smul_eq_mul, mul_one]
        apply Prod.ext
        · apply Subtype.ext; dsimp only; rw [hdot, add_assoc]
          have : b • u + b • u = 0 := by
            funext j; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
          rw [this, add_zero]
        · exact hdot
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; dsimp only; rw [add_assoc]
        have : dotProduct a x • u + dotProduct a x • u = 0 := by
          funext j; simp only [Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _
        rw [this, add_zero] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, ZMod.card, card_subspace_eq_two_pow_pivotRows H,
      card_subspace_eq_two_pow_pivotRows K, ← pow_succ] at hc
  exact Nat.pow_right_injective (by omega) hc

/-- If `a ∉ K^⊥`, for any `x0` and `c0 : ZMod 2`, there exists `u ∈ K` with `a ⬝ (x0 + u) = c0`. -/
lemma exists_affine_lift {s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (x0 : Fin s → ZMod 2) {a : Fin s → ZMod 2} (ha : a ∉ perpSubspace K) (c0 : ZMod 2) :
    ∃ u ∈ K, dotProduct a (x0 + u) = c0 := by
  have hex : ∃ u0 ∈ K, dotProduct a u0 = 1 := by
    by_contra hno; push Not at hno
    apply ha; intro x hx
    rcases zmod2_cases (dotProduct a x) with h0 | h1
    · exact h0
    · exact absurd h1 (hno x hx)
  rcases hex with ⟨u0, hu0K, hu01⟩
  refine ⟨(c0 + dotProduct a x0) • u0, K.smul_mem _ hu0K, ?_⟩
  rw [dotProduct_add, dotProduct_smul, hu01, smul_eq_mul, mul_one, add_left_comm,
      CharTwo.add_self_eq_zero, add_zero]

/-- Cardinality of vectors in `perpSubspace K` and its complement, parameterized by `(pivotRows K).card`. -/
lemma card_filter_perp_pair {s ell : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (hKell : (pivotRows K).card = ell)
    [DecidablePred fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K]
    [DecidablePred fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K] :
    (Finset.univ.filter fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K).card = 2 ^ (s - ell) ∧
    (Finset.univ.filter fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K).card = (2 ^ ell - 1) * 2 ^ (s - ell) := by
  classical
  have hell_le_s : ell ≤ s := by
    have := Finset.card_le_univ (pivotRows K); simpa [hKell] using this
  have hin : (Finset.univ.filter fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K).card = 2 ^ (s - ell) := by
    let := Classical.decPred (· ∈ perpSubspace K)
    have h1 : (Finset.univ.filter fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K) =
        Finset.univ.filter fun a0 : Fin s → ZMod 2 => a0 ∈ perpSubspace K := by ext a0; simp
    rw [h1, ← Fintype.card_subtype, card_perpSubspace K, hKell]
  have hout : (Finset.univ.filter fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K).card =
      (2 ^ ell - 1) * 2 ^ (s - ell) := by
    have htot : (Finset.univ.filter fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K).card +
        (Finset.univ.filter fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K).card = 2 ^ s := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin s → ZMod 2)))
        (p := fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K) (f := fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
      rw [← h1]
    rw [hin] at htot
    have hpow_s : 2 ^ s = 2 ^ ell * 2 ^ (s - ell) := by rw [← pow_add]; congr 1; omega
    have hsub_mul : 2 ^ ell * 2 ^ (s - ell) - 2 ^ (s - ell) = (2 ^ ell - 1) * 2 ^ (s - ell) := by
      rw [Nat.sub_mul, one_mul]
    omega
  exact ⟨hin, hout⟩

lemma one_sub_half_pow_pos (n : ℕ) : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
  have : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ := by
    rw [pow_succ']
    calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
      _ = (2 : ℝ)⁻¹ := mul_one _
  linarith

lemma card_pivotRows_top (s : ℕ) :
    (pivotRows (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2))).card = s := by
  let := Classical.decPred (· ∈ (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2)))
  have h1 := card_subspace_eq_two_pow_pivotRows (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2))
  have h2 : Fintype.card (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2)) = 2 ^ s := by
    have e : (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2)) ≃ (Fin s → ZMod 2) :=
      ⟨Subtype.val, fun x => ⟨x, Submodule.mem_top⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e]; simp [Fintype.card_fin, ZMod.card]
  exact Nat.pow_right_injective (by omega) (h1.symm.trans h2)

/-! ### Reduction from `BinGL b` to `FullColRank b (s + 1)` -/

/-- First `s` columns of a `b × (s + 1)` binary matrix. -/
def initCols {b s : ℕ} (M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2)) :
    Matrix (Fin b) (Fin s) (ZMod 2) :=
  Matrix.of fun r j => M r j.castSucc

/-- Last column (index `s`) of a `b × (s + 1)` binary matrix. -/
def lastCol {b s : ℕ} (M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2)) : Fin b → ZMod 2 :=
  fun r => M r (Fin.last s)

/-- Matching acceptance predicate on a `b × (s + 1)` binary matrix `M = (A, c)`. -/
def MatchHit {b s : ℕ} (M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2)) : Prop :=
  ∃ d : Fin b,
    matchPivot b (pivotRows (colSpan (initCols M) Finset.univ)) = some d ∧
    pivotRows (colSpan M Finset.univ) = insert d (pivotRows (colSpan (initCols M) Finset.univ))

/-- Shared helper: `colSpan` of the first `k` columns of `W.1` equals `colSpan W.1 (prefixSet b k)`. -/
private lemma colSpan_prefixCols_eq {b k : ℕ} (hk : k ≤ b) (W : BinGL b) :
    colSpan (Matrix.of fun r (j : Fin k) => W.1 r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) Finset.univ =
      colSpan W.1 (prefixSet b k) := by
  ext v; rw [mem_colSpan_iff, mem_colSpan_iff]
  constructor
  · rintro ⟨x, _, rfl⟩
    refine ⟨fun c => if hc : c.val < k then x ⟨c.val, hc⟩ else 0,
      fun c hc => by
        have hnc : ¬c.val < k := by simpa [prefixSet] using hc
        simp only [hnc, ↓reduceDIte], ?_⟩
    funext r; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin b => c.val < k)]
    have h0 : ∑ c ∈ Finset.univ.filter (fun c : Fin b => ¬c.val < k),
        W.1 r c * (if hc : c.val < k then x ⟨c.val, hc⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hnc : ¬c.val < k := (Finset.mem_filter.1 hc).2
        simp only [hnc, ↓reduceDIte, mul_zero]
    rw [h0, add_zero]; symm
    refine Finset.sum_bij (fun (j : Fin k) _ => (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin b))
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun c hc => ⟨⟨c.val, (Finset.mem_filter.1 hc).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ => by simp only [j.isLt, ↓reduceDIte, Fin.eta])
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩, by simp, ?_⟩
    funext r; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin b => c.val < k)]
    have h0 : ∑ c ∈ Finset.univ.filter (fun c : Fin b => ¬c.val < k), W.1 r c * x c = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have hnc : ¬c.val < k := (Finset.mem_filter.1 hc).2
        have : c ∉ prefixSet b k := by
          simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnc
        simp [hx c this]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun (j : Fin k) _ => (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin b))
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
      (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun c hc => ⟨⟨c.val, (Finset.mem_filter.1 hc).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)

/-- Exact marginal reduction: for any `S : Finset (Fin b)` (`|S| = s`, `s + 1 ≤ b`) and `z0 ∉ S`,
the acceptance rate of `orientedEdgeColor V S z0` over `BinGL b` equals the acceptance rate of
`MatchHit M` over `FullColRank b (s + 1)`. -/
theorem card_orientedEdge_mul_fullRank {b s : ℕ} (hs : s + 1 ≤ b)
    (S : Finset (Fin b)) (hScard : S.card = s) {z0 : Fin b} (hz0 : z0 ∉ S) :
    letI := Classical.decPred (fun M : FullColRank b (s + 1) => MatchHit M.1)
    Fintype.card {V : BinGL b // (orientedEdgeColor V S z0).isSome} * fullRankCount b (s + 1) =
      Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} * fullRankCount b b := by
  classical
  let prefS : Finset (Fin b) := prefixSet b s
  let idxZ : Fin b := ⟨s, by omega⟩
  have hz_not_pref : idxZ ∉ prefS := by simp [prefS, prefixSet, idxZ]
  have hcpref : prefS.card = S.card := by rw [card_prefixSet (by omega), hScard]
  let eS : {c : Fin b // c ∈ prefS} ≃ {c : Fin b // c ∈ S} := Fintype.equivOfCardEq (by simp [hcpref])
  have hc_ins : (insert idxZ prefS).card = (insert z0 S).card := by
    rw [Finset.card_insert_of_notMem hz_not_pref, Finset.card_insert_of_notMem hz0, hcpref]
  let eC : {c : Fin b // c ∈ (insert idxZ prefS)ᶜ} ≃ {c : Fin b // c ∈ (insert z0 S)ᶜ} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, Finset.card_compl, hc_ins])
  let σ : Equiv.Perm (Fin b) :=
    { toFun := fun c =>
        if hc : c ∈ prefS then (eS ⟨c, hc⟩).1
        else if hc2 : c = idxZ then z0
        else (eC ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).1
      invFun := fun c =>
        if hc : c ∈ S then (eS.symm ⟨c, hc⟩).1
        else if hc2 : c = z0 then idxZ
        else (eC.symm ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).1
      left_inv := fun c => by
        by_cases hc : c ∈ prefS
        · simp only [hc, ↓reduceDIte, (eS ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · by_cases hc2 : c = idxZ
          · subst hc2; simp [hc, hz0]
          · have hmemC : (eC ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).1 ∈ (insert z0 S)ᶜ :=
              (eC ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).2
            rw [Finset.mem_compl, Finset.mem_insert, not_or] at hmemC
            simp only [hc, hc2, ↓reduceDIte, hmemC.2, hmemC.1, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun c => by
        by_cases hc : c ∈ S
        · simp only [hc, ↓reduceDIte, (eS.symm ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · by_cases hc2 : c = z0
          · subst hc2; simp [hc, hz_not_pref]
          · have hmemC : (eC.symm ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).1 ∈ (insert idxZ prefS)ᶜ :=
              (eC.symm ⟨c, Finset.mem_compl.2 (by simp [hc, hc2])⟩).2
            rw [Finset.mem_compl, Finset.mem_insert, not_or] at hmemC
            simp only [hc, hc2, ↓reduceDIte, hmemC.2, hmemC.1, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have himgS : S.image σ.symm = prefS := by
    ext c; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simp [σ, hx]
    · intro hc; exact ⟨σ c, by simp [σ, hc], by simp⟩
  have hsigZ : σ.symm z0 = idxZ := by simp [σ, hz0]
  have himgU : (insert z0 S).image σ.symm = prefixSet b (s + 1) := by
    rw [Finset.image_insert, hsigZ, himgS]
    ext c; simp only [Finset.mem_insert, prefS, prefixSet, idxZ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | hlt)
      · simp
      · omega
    · intro hlt; by_cases h : c.val = s
      · left; exact Fin.ext h
      · right; omega
  let firstMat (W : BinGL b) : FullColRank b (s + 1) :=
    ⟨Matrix.of fun r (j : Fin (s + 1)) => W.1 r ⟨j.val, lt_of_lt_of_le j.isLt hs⟩, fun x y hxy => by
      let pad (z : Fin (s + 1) → ZMod 2) : Fin b → ZMod 2 := fun c => if hc : c.val < s + 1 then z ⟨c.val, hc⟩ else 0
      have hpad : W.1.mulVec (pad x) = W.1.mulVec (pad y) := by
        funext r
        have hsum_eq : ∀ z : Fin (s + 1) → ZMod 2, W.1.mulVec (pad z) r =
            (Matrix.of fun r (j : Fin (s + 1)) => W.1 r ⟨j.val, lt_of_lt_of_le j.isLt hs⟩).mulVec z r := by
          intro z
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin b => c.val < s + 1)]
          have h0 : ∑ c ∈ Finset.univ.filter (fun c : Fin b => ¬c.val < s + 1), W.1 r c * pad z c = 0 :=
            Finset.sum_eq_zero fun c hc => by
              have hnc : ¬c.val < s + 1 := (Finset.mem_filter.1 hc).2
              simp only [pad, hnc, ↓reduceDIte, mul_zero]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun c hc => (⟨c.val, (Finset.mem_filter.1 hc).2⟩ : Fin (s + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hs⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun c hc => by
              have hlt : c.val < s + 1 := (Finset.mem_filter.1 hc).2
              simp only [pad, hlt, ↓reduceDIte])
        rw [hsum_eq x, hsum_eq y, congrFun hxy r]
      have heq := W.2 hpad
      funext j
      have hj := congrFun heq ⟨j.val, lt_of_lt_of_le j.isLt hs⟩
      simp only [pad, j.isLt, ↓reduceDIte, Fin.eta] at hj
      exact hj⟩
  have hcolS : ∀ W : BinGL b, colSpan (initCols (firstMat W).1) Finset.univ = colSpan W.1 prefS := fun W => by
    have hinit : initCols (firstMat W).1 =
        Matrix.of fun r (j : Fin s) => W.1 r ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ := by
      ext r j; rfl
    rw [hinit]; exact colSpan_prefixCols_eq (by omega) W
  have hcolU : ∀ W : BinGL b, colSpan (firstMat W).1 Finset.univ = colSpan W.1 (prefixSet b (s + 1)) := fun W =>
    colSpan_prefixCols_eq hs W
  have hiff : ∀ V : BinGL b,
      (orientedEdgeColor V S z0).isSome ↔ MatchHit (firstMat (permColsGL σ V)).1 := by
    intro V
    have h1 : colSpan (initCols (firstMat (permColsGL σ V)).1) Finset.univ = colSpan V.1 S := by
      rw [hcolS, ← himgS, colSpan_permColsGL]
    have h2 : colSpan (firstMat (permColsGL σ V)).1 Finset.univ = colSpan V.1 (insert z0 S) := by
      rw [hcolU, ← himgU, colSpan_permColsGL]
    unfold orientedEdgeColor MatchHit
    rw [h1, h2]
    cases matchPivot b (pivotRows (colSpan V.1 S)) with
    | none => simp
    | some d =>
      dsimp only
      split_ifs with hpu
      · simp [hpu]
      · simp [hpu]
  let e1 : {V : BinGL b // (orientedEdgeColor V S z0).isSome} ≃
      {W : BinGL b // MatchHit (firstMat W).1} :=
    { toFun := fun ⟨V, hV⟩ => ⟨permColsGL σ V, (hiff V).1 hV⟩
      invFun := fun ⟨W, hW⟩ => ⟨permColsGL σ.symm W, (hiff _).2 (by
        have hcancel : permColsGL σ (permColsGL σ.symm W) = W := Subtype.ext (by ext r c; simp [permColsGL])
        rwa [hcancel])⟩
      left_inv := fun ⟨V, _⟩ => Subtype.ext (Subtype.ext (by ext r c; simp [permColsGL]))
      right_inv := fun ⟨W, _⟩ => Subtype.ext (Subtype.ext (by ext r c; simp [permColsGL])) }
  let e2 : {W : BinGL b // MatchHit (firstMat W).1} ≃
      Σ M : {M : FullColRank b (s + 1) // MatchHit M.1},
        {W : BinGL b // ∀ r (j : Fin (s + 1)), W.1 r ⟨j.val, lt_of_lt_of_le j.isLt hs⟩ = M.1.1 r j} :=
    { toFun := fun ⟨W, hW⟩ => ⟨⟨firstMat W, hW⟩, ⟨W, fun _ _ => rfl⟩⟩
      invFun := fun ⟨⟨M, hM⟩, ⟨W, hW⟩⟩ => ⟨W, by
        have hfeq : firstMat W = M := Subtype.ext (Matrix.ext fun r j => hW r j)
        rwa [hfeq]⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨M, hM⟩, ⟨W, hW⟩⟩ => by
        have hfeq : firstMat W = M := Subtype.ext (Matrix.ext fun r j => hW r j)
        refine Sigma.ext (Subtype.ext hfeq) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ => by simp only [hfeq])).2 rfl }
  rw [Fintype.card_congr e1, Fintype.card_congr e2, Fintype.card_sigma, Finset.sum_mul]
  have hfib : ∀ M : {M : FullColRank b (s + 1) // MatchHit M.1},
      Fintype.card {W : BinGL b // ∀ r (j : Fin (s + 1)), W.1 r ⟨j.val, lt_of_lt_of_le j.isLt hs⟩ = M.1.1 r j} *
        fullRankCount b (s + 1) = fullRankCount b b :=
    fun M => by convert card_binGL_extensions hs M.1
  simp [hfib]

/-! ### Case `s = 1`: exact count `≥ 1/3` -/

lemma card_matchHit_one {b : ℕ} (hb : 2 ≤ b) :
    letI := Classical.decPred (fun M : FullColRank b 2 => MatchHit M.1)
    Fintype.card (FullColRank b 2) ≤ 3 * Fintype.card {M : FullColRank b 2 // MatchHit M.1} := by
  classical
  let mkGood (p : Fin (b - 1))
      (tailA : Fin (b - 1 - p.val) → ZMod 2) (cp : ZMod 2) (tailC : Fin (b - 2 - p.val) → ZMod 2) :
      Matrix (Fin b) (Fin 2) (ZMod 2) :=
    let a : Fin b → ZMod 2 := fun r =>
      if hr : r.val < p.val then 0
      else if hr2 : r.val = p.val then 1
      else tailA ⟨r.val - p.val - 1, by omega⟩
    let c : Fin b → ZMod 2 := fun r =>
      if hr : r.val < p.val then 0
      else if hr2 : r.val = p.val then cp
      else if hr3 : r.val = p.val + 1 then cp * a r + 1
      else tailC ⟨r.val - p.val - 2, by omega⟩
    Matrix.of fun r j => if j = 0 then a r else c r
  let Dom := Σ p : Fin (b - 1),
    (Fin (b - 1 - p.val) → ZMod 2) × ZMod 2 × (Fin (b - 2 - p.val) → ZMod 2)
  have hmk_good : ∀ d : Dom,
      Function.Injective (mkGood d.1 d.2.1 d.2.2.1 d.2.2.2).mulVec ∧
      MatchHit (mkGood d.1 d.2.1 d.2.2.1 d.2.2.2) := by
    rintro ⟨p, tailA, cp, tailC⟩
    set M := mkGood p tailA cp tailC
    let p0 : Fin b := ⟨p.val, by omega⟩
    let p1 : Fin b := ⟨p.val + 1, by omega⟩
    have ha_lt : ∀ r : Fin b, r < p0 → M r 0 = 0 := fun r hr => by
      have hlt : r.val < p.val := hr
      simp [M, mkGood, hlt]
    have ha_p0 : M p0 0 = 1 := by simp [M, mkGood, p0]
    have hc_lt : ∀ r : Fin b, r < p0 → M r 1 = 0 := fun r hr => by
      have hlt : r.val < p.val := hr
      simp [M, mkGood, hlt]
    have hc_p0 : M p0 1 = cp := by simp [M, mkGood, p0]
    have hc_p1 : M p1 1 = cp * M p1 0 + 1 := by
      have h1 : ¬(p.val + 1 < p.val) := by omega
      simp [M, mkGood, p1, h1]
    have hmul_eval : ∀ (x : Fin 2 → ZMod 2) (r : Fin b), M.mulVec x r = M r 0 * x 0 + M r 1 * x 1 := by
      intro x r; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hinj : Function.Injective M.mulVec := by
      intro x y hxy
      have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hp0 := congrFun h0 p0
      have hp1 := congrFun h0 p1
      rw [hmul_eval, ha_p0, hc_p0, one_mul] at hp0
      rw [hmul_eval, hc_p1] at hp1
      simp only [Pi.zero_apply] at hp0 hp1
      have hx0 : (x - y) 0 = cp * (x - y) 1 := CharTwo.add_eq_zero.1 hp0
      rw [hx0] at hp1
      have hcancel : M p1 0 * (cp * (x - y) 1) + (cp * M p1 0 + 1) * (x - y) 1 = (x - y) 1 := by
        have h1 : M p1 0 * (cp * (x - y) 1) + cp * M p1 0 * (x - y) 1 = 0 := by
          have : M p1 0 * (cp * (x - y) 1) = cp * M p1 0 * (x - y) 1 := by ring
          rw [this]; exact CharTwo.add_self_eq_zero _
        calc M p1 0 * (cp * (x - y) 1) + (cp * M p1 0 + 1) * (x - y) 1
            = (M p1 0 * (cp * (x - y) 1) + cp * M p1 0 * (x - y) 1) + (x - y) 1 := by ring
          _ = (x - y) 1 := by rw [h1, zero_add]
      have hx1 : (x - y) 1 = 0 := hcancel.symm.trans hp1
      have hx0' : (x - y) 0 = 0 := by rw [hx0, hx1, mul_zero]
      funext j; fin_cases j
      · exact sub_eq_zero.1 hx0'
      · exact sub_eq_zero.1 hx1
    have hinit_inj : Function.Injective (initCols M).mulVec := by
      intro x y hxy
      have h0 : (initCols M).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hp0 := congrFun h0 p0
      simp only [Matrix.mulVec, dotProduct, initCols, Matrix.of_apply, Fin.sum_univ_one, Fin.castSucc_zero,
        ha_p0, one_mul, Pi.zero_apply] at hp0
      funext j; fin_cases j; exact sub_eq_zero.1 hp0
    have hPA : pivotRows (colSpan (initCols M) Finset.univ) = {p0} := by
      have hp0_in : p0 ∈ pivotRows (colSpan (initCols M) Finset.univ) := by
        refine (mem_pivotRows_iff _ p0).2 ⟨fun r => M r 0,
          (mem_colSpan_iff _ _ _).2 ⟨fun _ => 1, by simp, by
            funext r; simp [Matrix.mulVec, dotProduct, initCols]⟩,
          ha_lt, by dsimp only; rw [ha_p0]; decide⟩
      have hcard : (pivotRows (colSpan (initCols M) Finset.univ)).card = 1 := by
        simpa using card_pivotRows_colSpan hinit_inj Finset.univ
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hp0_in) (by rw [hcard]; simp)).symm
    have hp1_in : p1 ∈ pivotRows (colSpan M Finset.univ) := by
      let v : Fin b → ZMod 2 := M.mulVec (fun j => if j = 0 then cp else 1)
      have hv_mem : v ∈ colSpan M Finset.univ := (mem_colSpan_iff M Finset.univ v).2 ⟨_, by simp, rfl⟩
      refine (mem_pivotRows_iff _ p1).2 ⟨v, hv_mem, ?_, ?_⟩
      · intro r hr
        simp only [v, hmul_eval, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one]
        have hlt_or : r < p0 ∨ r = p0 := by
          have hrlt : r.val < p.val + 1 := hr
          by_cases h : r.val = p.val
          · right; exact Fin.ext h
          · left; exact Fin.lt_def.2 (show r.val < p.val by omega)
        rcases hlt_or with hlt | rfl
        · rw [ha_lt r hlt, hc_lt r hlt]; simp
        · rw [ha_p0, hc_p0, one_mul]; exact CharTwo.add_self_eq_zero cp
      · simp only [v, hmul_eval, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one, hc_p1]
        have : M p1 0 * cp + (cp * M p1 0 + 1) = 1 := by
          have hcomm : M p1 0 * cp = cp * M p1 0 := mul_comm _ _
          rw [hcomm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rw [this]; decide
    have hPU : pivotRows (colSpan M Finset.univ) = insert p1 (pivotRows (colSpan (initCols M) Finset.univ)) := by
      have hsub : insert p1 (pivotRows (colSpan (initCols M) Finset.univ)) ⊆ pivotRows (colSpan M Finset.univ) := by
        rw [Finset.insert_subset_iff]
        refine ⟨hp1_in, pivotRows_mono fun v hv => ?_⟩
        rcases (mem_colSpan_iff _ _ _).1 hv with ⟨x, _, rfl⟩
        refine (mem_colSpan_iff M Finset.univ _).2 ⟨fun j => if j = 0 then x 0 else 0, by simp, ?_⟩
        funext r
        simp [Matrix.mulVec, dotProduct, initCols]
      have hne : p1 ≠ p0 := by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
      have hcard_ins : (insert p1 (pivotRows (colSpan (initCols M) Finset.univ))).card = 2 := by
        rw [hPA, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      have hcard_M : (pivotRows (colSpan M Finset.univ)).card = 2 := by
        simpa using card_pivotRows_colSpan hinj Finset.univ
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hmatch : matchPivot b (pivotRows (colSpan (initCols M) Finset.univ)) = some p1 := by
      rw [hPA]; unfold matchPivot
      have hnth : nthElem ({p0} : Finset (Fin b)) 0 = p.val := by unfold nthElem; simp [p0]
      simp [hnth, p1, show p.val + 1 < b by omega]
    exact ⟨hinj, ⟨p1, hmatch, hPU⟩⟩
  let emb : Dom → {M : FullColRank b 2 // MatchHit M.1} := fun d =>
    ⟨⟨mkGood d.1 d.2.1 d.2.2.1 d.2.2.2, (hmk_good d).1⟩, (hmk_good d).2⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨p1, a1, cp1, c1⟩ ⟨p2, a2, cp2, c2⟩ h
    have hM : mkGood p1 a1 cp1 c1 = mkGood p2 a2 cp2 c2 := congrArg (fun x => x.1.1) h
    have hp : p1 = p2 := by
      apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := congrFun (congrFun hM ⟨p1.val, by omega⟩) 0
        have hlt2 : p1.val < p2.val := hlt
        simp [mkGood, hlt2] at h1
      · have h2 := congrFun (congrFun hM ⟨p2.val, by omega⟩) 0
        have hlt1 : p2.val < p1.val := hgt
        simp [mkGood, hlt1] at h2
    subst hp
    have ha : a1 = a2 := by
      funext j
      have hr := congrFun (congrFun hM ⟨p1.val + 1 + j.val, by omega⟩) 0
      have h1 : ¬(p1.val + 1 + j.val < p1.val) := by omega
      have h2 : ¬(p1.val + 1 + j.val = p1.val) := by omega
      have h3 : p1.val + 1 + j.val - p1.val - 1 = j.val := by omega
      simpa [mkGood, h1, h2, h3] using hr
    have hcp : cp1 = cp2 := by
      have hr := congrFun (congrFun hM ⟨p1.val, by omega⟩) 1
      simpa [mkGood] using hr
    have hc : c1 = c2 := by
      funext j
      have hr := congrFun (congrFun hM ⟨p1.val + 2 + j.val, by omega⟩) 1
      have h1 : ¬(p1.val + 2 + j.val < p1.val) := by omega
      have h2 : ¬(p1.val + 2 + j.val = p1.val) := by omega
      have h3 : ¬(p1.val + 2 + j.val = p1.val + 1) := by omega
      have h4 : p1.val + 2 + j.val - p1.val - 2 = j.val := by omega
      simpa [mkGood, h1, h2, h3, h4] using hr
    subst ha hcp hc; rfl
  have hcard_dom : 3 * Fintype.card Dom + 4 = 4 ^ b := by
    have hdom_sum : Fintype.card Dom = ∑ p : Fin (b - 1), 4 ^ (b - 1 - p.val) := by
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hpow : 2 ^ (b - 1 - p.val) * (2 * 2 ^ (b - 2 - p.val)) = 4 ^ (b - 1 - p.val) := by
        have heq : 4 = 2 ^ 2 := by norm_num
        rw [heq, ← pow_mul, ← pow_succ', ← pow_add]
        congr 1; omega
      exact hpow
    rw [hdom_sum, Fin.sum_univ_eq_sum_range (fun j => 4 ^ (b - 1 - j))]
    have hrev : ∑ j ∈ Finset.range (b - 1), 4 ^ (b - 1 - j) = ∑ j ∈ Finset.range (b - 1), 4 ^ (j + 1) := by
      refine Finset.sum_bij (fun j _ => b - 2 - j)
        (fun j hj => Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
        (fun a ha c hc h => by have := Finset.mem_range.1 ha; have := Finset.mem_range.1 hc; omega)
        (fun y hy => ⟨b - 2 - y, Finset.mem_range.2 (by have := Finset.mem_range.1 hy; omega), by
          have := Finset.mem_range.1 hy; omega⟩)
        (fun j hj => by have := Finset.mem_range.1 hj; congr 1; omega)
    rw [hrev]
    suffices ∀ n : ℕ, 3 * (∑ j ∈ Finset.range n, 4 ^ (j + 1)) + 4 = 4 ^ (n + 1) by
      have h := this (b - 1)
      have hb1 : b - 1 + 1 = b := by omega
      rwa [hb1] at h
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      omega
  have hle_good : Fintype.card Dom ≤ Fintype.card {M : FullColRank b 2 // MatchHit M.1} :=
    Fintype.card_le_of_injective emb hemb_inj
  have hfull2 : Fintype.card (FullColRank b 2) = (2 ^ b - 1) * (2 ^ b - 2) := by
    rw [card_fullColRank]; unfold fullRankCount; simp [Fin.prod_univ_two]
  rw [hfull2]
  have hpow4 : (2 ^ b) * (2 ^ b) = 4 ^ b := by rw [← mul_pow]; norm_num
  have h2b : 2 ≤ 2 ^ b := le_trans (by norm_num : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hb)
  have hbound : (2 ^ b - 1) * (2 ^ b - 2) + 4 ≤ 4 ^ b := by
    rw [← hpow4]; zify [h2b, show 1 ≤ 2 ^ b by omega]; nlinarith
  omega

/-! ### Row-Scan Operations for Markov Chain -/

/-- First `s` entries of row `r` of a `k × (s + 1)` binary matrix. -/
def rowA {k s : ℕ} (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) (r : Fin k) : Fin s → ZMod 2 :=
  fun j => N r j.castSucc

/-- Last entry (column `s`) of row `r` of a `k × (s + 1)` binary matrix. -/
def colC {k s : ℕ} (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) (r : Fin k) : ZMod 2 :=
  N r (Fin.last s)

/-- Drop row `0` of a `(k + 1) × (s + 1)` binary matrix. -/
def tailMat {k s : ℕ} (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2)) :
    Matrix (Fin k) (Fin (s + 1)) (ZMod 2) :=
  Matrix.of fun r c => N r.succ c

/-- Prepend a single row `(a0, c0)` to a `k × (s + 1)` binary matrix. -/
def consMat {k s : ℕ} (a0 : Fin s → ZMod 2) (c0 : ZMod 2)
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) :=
  Matrix.of fun r => Fin.cases (Fin.snoc a0 c0) (fun i => N i) r

/-- Equivalence splitting row `0` off a `(k + 1) × (s + 1)` matrix. -/
def matSplitEquiv (k s : ℕ) :
    Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) ≃
      ((Fin s → ZMod 2) × ZMod 2) × Matrix (Fin k) (Fin (s + 1)) (ZMod 2) where
  toFun N := ((rowA N 0, colC N 0), tailMat N)
  invFun p := consMat p.1.1 p.1.2 p.2
  left_inv N := by
    ext r c; refine Fin.cases ?_ (fun i => rfl) r
    refine Fin.lastCases ?_ ?_ c <;> simp [consMat, rowA, colC]
  right_inv p := by
    rcases p with ⟨⟨a0, c0⟩, N⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext j; simp [rowA, consMat]
    · simp [colC, consMat]
    · ext i c; simp [tailMat, consMat]

lemma rowA_consMat_zero {k s : ℕ} (a0 : Fin s → ZMod 2) (c0 : ZMod 2)
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) : rowA (consMat a0 c0 N) 0 = a0 := by
  funext j; simp [rowA, consMat]

lemma colC_consMat_zero {k s : ℕ} (a0 : Fin s → ZMod 2) (c0 : ZMod 2)
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) : colC (consMat a0 c0 N) 0 = c0 := by
  simp [colC, consMat]

lemma tailMat_consMat {k s : ℕ} (a0 : Fin s → ZMod 2) (c0 : ZMod 2)
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) : tailMat (consMat a0 c0 N) = N := by
  ext i c; simp [tailMat, consMat]

lemma card_mat_split {k s : ℕ} (P : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) → Prop) :
    letI := Classical.decPred P
    letI := fun (a0 : Fin s → ZMod 2) (c0 : ZMod 2) => Classical.decPred (fun N' => P (consMat a0 c0 N'))
    Fintype.card {N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) // P N} =
      ∑ a0 : Fin s → ZMod 2, ∑ c0 : ZMod 2,
        Fintype.card {N' : Matrix (Fin k) (Fin (s + 1)) (ZMod 2) // P (consMat a0 c0 N')} := by
  classical
  let e1 : {N // P N} ≃
      {p : ((Fin s → ZMod 2) × ZMod 2) × Matrix (Fin k) (Fin (s + 1)) (ZMod 2) // P (consMat p.1.1 p.1.2 p.2)} :=
    Equiv.subtypeEquiv (matSplitEquiv k s) fun N => by
      have h : consMat (rowA N 0) (colC N 0) (tailMat N) = N := (matSplitEquiv k s).left_inv N
      dsimp only [matSplitEquiv, Equiv.coe_fn_mk]; rw [h]
  let e2 : {p : ((Fin s → ZMod 2) × ZMod 2) × Matrix (Fin k) (Fin (s + 1)) (ZMod 2) // P (consMat p.1.1 p.1.2 p.2)} ≃
      Σ a0 : Fin s → ZMod 2, Σ c0 : ZMod 2,
        {N' : Matrix (Fin k) (Fin (s + 1)) (ZMod 2) // P (consMat a0 c0 N')} :=
    { toFun := fun ⟨⟨⟨a0, c0⟩, N'⟩, h⟩ => ⟨a0, c0, ⟨N', h⟩⟩
      invFun := fun ⟨a0, c0, ⟨N', h⟩⟩ => ⟨⟨⟨a0, c0⟩, N'⟩, h⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun a0 _ => Fintype.card_sigma

/-- Cast the row dimension of a matrix along an equality `h : k1 = k2`. -/
def castRows {k1 k2 s : ℕ} (h : k1 = k2) (N : Matrix (Fin k1) (Fin (s + 1)) (ZMod 2)) :
    Matrix (Fin k2) (Fin (s + 1)) (ZMod 2) :=
  Matrix.of fun r c => N (Fin.cast h.symm r) c

end

end C4aCapSet
