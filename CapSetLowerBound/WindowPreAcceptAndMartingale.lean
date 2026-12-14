module

public import CapSetLowerBound.BinGLFullRankAndS1

@[expose] public section

namespace C4aCapSet

section
/-! ### Window & Pre-Window Acceptance Markov Predicates and Martingale Counting -/

open scoped Classical in
/-- Post-anchor `rem`-row window + `r_tail`-row full-rank tail acceptance predicate. -/
noncomputable def WindowAccept {s : ℕ} (tbl : List (ℕ × ℕ)) (r_tail : ℕ) :
    (rem : ℕ) → ℕ → ℕ → Option ℕ →
    Submodule (ZMod 2) (Fin s → ZMod 2) → (Fin s → ZMod 2) →
    Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2) → Prop
  | 0, _, mask, dep, K, _, N =>
      (match lookupTable tbl mask, dep with
       | some t, some d => t = d
       | _, _ => False) ∧
      (∀ x ∈ K, (∀ i : Fin r_tail, dotProduct (rowA N i) x = 0) → x = 0)
  | rem + 1, j, mask, dep, K, x0, N =>
      if hperp : rowA N 0 ∉ perpSubspace K then
        WindowAccept tbl r_tail rem (j + 1) (maskSet mask j) dep
          (K ⊓ LinearMap.ker (dotLin (rowA N 0)))
          (x0 + (exists_affine_lift K x0 hperp (colC N 0)).choose) (tailMat N)
      else
        match dep with
        | none =>
            if colC N 0 = dotProduct (rowA N 0) x0 then
              WindowAccept tbl r_tail rem (j + 1) mask none K x0 (tailMat N)
            else
              WindowAccept tbl r_tail rem (j + 1) mask (some j) K x0 (tailMat N)
        | some t =>
            WindowAccept tbl r_tail rem (j + 1) mask (some t) K x0 (tailMat N)

open scoped Classical in
/-- Full pre-window + window + tail acceptance predicate on `k` rows (`w ≥ 1`). -/
noncomputable def PreAccept {s : ℕ} (tbl : List (ℕ × ℕ)) (m w : ℕ) :
    (k : ℕ) → Submodule (ZMod 2) (Fin s → ZMod 2) → (Fin s → ZMod 2) →
    Matrix (Fin k) (Fin (s + 1)) (ZMod 2) → Prop
  | 0, _, _, _ => False
  | k + 1, K, x0, N =>
      if hle : w ≤ k + 1 then
        if (pivotRows K).card = m then
          WindowAccept tbl (k + 1 - w) w 0 0 none K x0 (castRows (by omega) N)
        else if hperp : rowA N 0 ∉ perpSubspace K then
          PreAccept tbl m w k
            (K ⊓ LinearMap.ker (dotLin (rowA N 0)))
            (x0 + (exists_affine_lift K x0 hperp (colC N 0)).choose) (tailMat N)
        else if colC N 0 = dotProduct (rowA N 0) x0 then
          PreAccept tbl m w k K x0 (tailMat N)
        else False
      else False

/-- Post-window tail bound: for `|pivotRows K| ≤ m`, the fraction of `r × (s + 1)` matrices
whose `A`-rows annihilate `K` is at least `1 - 2^m / 2^r`. -/
lemma card_tail_fullRank {s r m : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (hKm : (pivotRows K).card ≤ m) :
    letI := Classical.decPred (fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
      ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0)
    ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r) * (2 : ℝ) ^ (r * (s + 1)) ≤
      (Fintype.card {N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) //
        ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0} : ℝ) := by
  classical
  let Good := Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
    ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0
  let Bad := Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
    ∃ x ∈ K, x ≠ 0 ∧ ∀ i : Fin r, dotProduct (rowA N i) x = 0
  have htot : Good.card + Bad.card = 2 ^ (r * (s + 1)) := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro N hG hB
      rcases (Finset.mem_filter.1 hB).2 with ⟨x, hxK, hxne, h0⟩
      exact hxne ((Finset.mem_filter.1 hG).2 x hxK h0)
    have hunion : Good ∪ Bad = Finset.univ := by
      ext N; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0
      · exact Or.inl h
      · push Not at h; rcases h with ⟨x, hxK, h0, hne⟩; exact Or.inr ⟨x, hxK, hne, h0⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← Fintype.card_congr Matrix.of] at hc
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul] at hc
    rw [mul_comm (s + 1) r] at hc; exact hc
  have hbad_x : ∀ x : Fin s → ZMod 2, x ≠ 0 →
      (Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
        ∀ i : Fin r, dotProduct (rowA N i) x = 0).card = 2 ^ (r * s) := by
    intro x hne
    have hex : ∃ j0 : Fin s, x j0 = 1 := by
      by_contra hno; push Not at hno
      apply hne; funext j; rcases zmod2_cases (x j) with h0 | h1
      · exact h0
      · exact absurd h1 (hno j)
    rcases hex with ⟨j0, hj0⟩
    let Rest := {c : Fin (s + 1) // c ≠ j0.castSucc}
    have hcard_rest : Fintype.card Rest = s := by
      have hcomp := Fintype.card_subtype_compl (fun c : Fin (s + 1) => c = j0.castSucc)
      have hsing : Fintype.card {c : Fin (s + 1) // c = j0.castSucc} = 1 := by simp
      change Fintype.card {c : Fin (s + 1) // ¬c = j0.castSucc} = s
      rw [hcomp, hsing, Fintype.card_fin]; omega
    let e : {N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) // ∀ i : Fin r, dotProduct (rowA N i) x = 0} ≃
        (Fin r → Rest → ZMod 2) :=
      { toFun := fun N i c => N.1 i c.1
        invFun := fun f =>
          let N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) := Matrix.of fun i c =>
            if hc : c = j0.castSucc then
              ∑ j : Fin s, if hj : j = j0 then 0
                else f i ⟨j.castSucc, fun h => hj (Fin.castSucc_injective s h)⟩ * x j
            else f i ⟨c, hc⟩
          have hN : ∀ i : Fin r, dotProduct (rowA N i) x = 0 := by
            intro i; unfold dotProduct
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            have h1 : rowA N i j0 * x j0 =
                ∑ j : Fin s, if hj : j = j0 then 0
                  else f i ⟨j.castSucc, fun h => hj (Fin.castSucc_injective s h)⟩ * x j := by
              simp [rowA, N, hj0]
            have h2 : ∑ j ∈ Finset.univ.erase j0, rowA N i j * x j =
                ∑ j : Fin s, if hj : j = j0 then 0
                  else f i ⟨j.castSucc, fun h => hj (Fin.castSucc_injective s h)⟩ * x j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
              simp only [↓reduceDIte, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j ≠ j0 := (Finset.mem_erase.1 hj).1
              have hnc : j.castSucc ≠ j0.castSucc := fun h => hne (Fin.castSucc_injective s h)
              simp [rowA, N, hne, hnc]
            rw [h1, h2]; exact CharTwo.add_self_eq_zero _
          ⟨N, hN⟩
        left_inv := fun ⟨N, hN⟩ => by
          apply Subtype.ext; ext i c; dsimp only [Matrix.of_apply]
          by_cases hc : c = j0.castSucc
          · subst hc; simp only [↓reduceDIte]
            have h0 := hN i; unfold dotProduct at h0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at h0
            have h1 : rowA N i j0 * x j0 = N i j0.castSucc := by simp [rowA, hj0]
            rw [h1] at h0
            have heq : N i j0.castSucc = ∑ x_1 ∈ Finset.univ.erase j0, rowA N i x_1 * x x_1 :=
              CharTwo.add_eq_zero.1 h0
            rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            simp only [↓reduceDIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ j0 := (Finset.mem_erase.1 hj).1
            simp [rowA, hne]
          · simp [hc]
        right_inv := fun f => by funext i c; simp [c.2] }
    have hce := Fintype.card_congr e
    rw [Fintype.card_subtype] at hce
    rw [hce]; simp only [Fintype.card_fun, Fintype.card_fin, hcard_rest, ZMod.card, ← pow_mul, mul_comm]
  have hbad_le : Bad.card ≤ (2 ^ m) * 2 ^ (r * s) := by
    let Kfin : Finset (Fin s → ZMod 2) := Finset.univ.filter fun x => x ∈ K ∧ x ≠ 0
    have hsub : Bad ⊆ Kfin.biUnion fun x =>
        Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
          ∀ i : Fin r, dotProduct (rowA N i) x = 0 := by
      intro N hN
      rcases (Finset.mem_filter.1 hN).2 with ⟨x, hxK, hxne, h0⟩
      exact Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxK, hxne⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
    have hcard_Kfin : Kfin.card ≤ 2 ^ m := by
      have h1 : Kfin.card ≤ Fintype.card K := by
        rw [Fintype.card_subtype]
        exact Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
      rw [card_subspace_eq_two_pow_pivotRows K] at h1
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) hKm)
    calc Bad.card
        ≤ (Kfin.biUnion fun x => Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
            ∀ i : Fin r, dotProduct (rowA N i) x = 0).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ Kfin, (Finset.univ.filter fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
            ∀ i : Fin r, dotProduct (rowA N i) x = 0).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ Kfin, 2 ^ (r * s) := Finset.sum_congr rfl fun x hx => hbad_x x (Finset.mem_filter.1 hx).2.2
      _ = Kfin.card * 2 ^ (r * s) := by simp
      _ ≤ 2 ^ m * 2 ^ (r * s) := Nat.mul_le_mul_right _ hcard_Kfin
  have hGood_eq :
      letI := Classical.decPred (fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
        ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0)
      Fintype.card {N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) //
        ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0} = Good.card := by
    convert Fintype.card_subtype (p := fun N : Matrix (Fin r) (Fin (s + 1)) (ZMod 2) =>
      ∀ x ∈ K, (∀ i : Fin r, dotProduct (rowA N i) x = 0) → x = 0)
  rw [hGood_eq]
  have htot_r : (Good.card : ℝ) + (Bad.card : ℝ) = (2 : ℝ) ^ (r * (s + 1)) := by exact_mod_cast htot
  have hbad_r : (Bad.card : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (r * s) := by exact_mod_cast hbad_le
  have hpow_r : (2 : ℝ) ^ m / (2 : ℝ) ^ r * (2 : ℝ) ^ (r * (s + 1)) = (2 : ℝ) ^ m * (2 : ℝ) ^ (r * s) := by
    have hsplit : (2 : ℝ) ^ (r * (s + 1)) = (2 : ℝ) ^ r * (2 : ℝ) ^ (r * s) := by
      rw [← pow_add]; congr 1; ring
    rw [hsplit]; have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [hne]
  linarith

open scoped Classical in
private lemma windowAccept_step_piv {s : ℕ} (tbl : List (ℕ × ℕ)) (m r_tail rem j mask ell : ℕ)
    (dep : Option ℕ) (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2)
    (hms : m ≤ s) (hKell : (pivotRows K).card = ell) (hlem : ell ≤ m)
    (ih : ∀ (j' mask' ell' : ℕ) (dep' : Option ℕ) (K' : Submodule (ZMod 2) (Fin s → ZMod 2))
      (x0' : Fin s → ZMod 2), (pivotRows K').card = ell' → ell' ≤ m →
      letI := Classical.decPred (WindowAccept tbl r_tail rem j' mask' dep' K' x0')
      ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
        ((windowDPInt tbl m rem j' mask' ell' dep' : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
        (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) ≤
        (Fintype.card {N : Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2) //
          WindowAccept tbl r_tail rem j' mask' dep' K' x0' N} : ℝ)) :
    let factor : ℝ := ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
      (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) / (2 : ℝ) ^ (rem * (m + 1))
    let P := WindowAccept tbl r_tail (rem + 1) j mask dep K x0
    factor * (2 : ℝ) ^ (s - m) *
      ((if ell > 0 then (2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
        windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep else 0 : ℕ) : ℝ) ≤
    ∑ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K),
      ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
  classical
  intro factor P
  have hcard_out := (card_filter_perp_pair K hKell).2
  by_cases hell : ell > 0
  · simp only [hell, ↓reduceIte]
    have hterm : ∀ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K),
        ∀ c0 : ZMod 2,
        factor * (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ) ≤
          (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
      intro a0 ha0 c0
      have hnot : a0 ∉ perpSubspace K := (Finset.mem_filter.1 ha0).2
      have hK' : (pivotRows (K ⊓ LinearMap.ker (dotLin a0))).card = ell - 1 := by
        have := card_ker_hyperplane K hnot; omega
      have hih := ih (j + 1) (maskSet mask j) (ell - 1) dep
        (K ⊓ LinearMap.ker (dotLin a0)) (x0 + (exists_affine_lift K x0 hnot c0).choose) hK' (by omega)
      have hP_eq : ∀ N', P (consMat a0 c0 N') ↔
          WindowAccept tbl r_tail rem (j + 1) (maskSet mask j) dep
            (K ⊓ LinearMap.ker (dotLin a0)) (x0 + (exists_affine_lift K x0 hnot c0).choose) N' := by
        intro N'
        simp only [P, WindowAccept, rowA_consMat_zero, colC_consMat_zero, tailMat_consMat,
          hnot, not_false_eq_true, ↓reduceDIte]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]
      calc factor * (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ)
          = ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
              ((windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ) /
                (2 : ℝ) ^ (rem * (m + 1))) *
              (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) := by unfold factor; ring
        _ ≤ _ := hih
    calc factor * (2 : ℝ) ^ (s - m) *
          (((2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
            windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℕ) : ℝ)
        = ((2 ^ ell - 1) * 2 ^ (s - ell) : ℕ) * (2 : ℝ) *
            (factor * (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ)) := by
              push_cast
              have hpow : (2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m + 1 - ell) = (2 : ℝ) ^ (s - ell) * 2 := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
              calc factor * (2 : ℝ) ^ (s - m) *
                    (((2 ^ ell - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - ell) *
                      (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ))
                  = ((2 ^ ell - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m + 1 - ell)) *
                      (factor * (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ)) := by ring
                _ = _ := by rw [hpow]; ring
      _ = ∑ _a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K),
            ∑ _c0 : ZMod 2, (factor * (windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep : ℝ)) := by
              simp [hcard_out, Finset.sum_const, nsmul_eq_mul, ZMod.card, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun c0 _ => hterm a0 ha0 c0
  · simp only [hell, ↓reduceIte, Nat.cast_zero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

open scoped Classical in
private lemma windowAccept_step_miss {s : ℕ} (tbl : List (ℕ × ℕ)) (m r_tail rem j mask ell : ℕ)
    (dep : Option ℕ) (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2)
    (hms : m ≤ s) (hKell : (pivotRows K).card = ell) (hlem : ell ≤ m)
    (ih : ∀ (j' mask' ell' : ℕ) (dep' : Option ℕ) (K' : Submodule (ZMod 2) (Fin s → ZMod 2))
      (x0' : Fin s → ZMod 2), (pivotRows K').card = ell' → ell' ≤ m →
      letI := Classical.decPred (WindowAccept tbl r_tail rem j' mask' dep' K' x0')
      ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
        ((windowDPInt tbl m rem j' mask' ell' dep' : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
        (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) ≤
        (Fintype.card {N : Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2) //
          WindowAccept tbl r_tail rem j' mask' dep' K' x0' N} : ℝ)) :
    let factor : ℝ := ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
      (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) / (2 : ℝ) ^ (rem * (m + 1))
    let P := WindowAccept tbl r_tail (rem + 1) j mask dep K x0
    factor * (2 : ℝ) ^ (s - m) *
      ((Option.rec
        (2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell none +
         2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell (some j))
        (fun t => 2 ^ (m + 1 - ell) * windowDPInt tbl m rem (j + 1) mask ell (some t))
        dep : ℕ) : ℝ) ≤
    ∑ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
      ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
  classical
  intro factor P
  have hcard_in := (card_filter_perp_pair K hKell).1
  cases dep with
  | none =>
    have hterm : ∀ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
        factor * ((windowDPInt tbl m rem (j + 1) mask ell none : ℝ) +
          (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ)) ≤
        ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
      intro a0 ha0
      have hin : a0 ∈ perpSubspace K := not_not.1 (Finset.mem_filter.1 ha0).2
      have hnot : ¬(a0 ∉ perpSubspace K) := fun h => h hin
      set c_eq := dotProduct a0 x0
      set c_ne := c_eq + 1
      have hne_c : c_eq ≠ c_ne := by
        intro h; have : (0 : ZMod 2) = 1 := by
          have h1 := congrArg (· + c_eq) h
          simp only [c_ne, add_comm c_eq 1, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
          exact h1
        exact absurd this (by decide)
      have huniv2 : (Finset.univ : Finset (ZMod 2)) = {c_eq, c_ne} := by
        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases c_eq with h | h <;>
        simp [c_ne, h]
        decide
      rw [huniv2, Finset.sum_pair hne_c]
      have h1 : factor * (windowDPInt tbl m rem (j + 1) mask ell none : ℝ) ≤
          (Fintype.card {N' // P (consMat a0 c_eq N')} : ℝ) := by
        have hP_eq : ∀ N', P (consMat a0 c_eq N') ↔
            WindowAccept tbl r_tail rem (j + 1) mask none K x0 N' := fun N' => by
          simp only [P, WindowAccept, rowA_consMat_zero, colC_consMat_zero, tailMat_consMat,
            hnot, ↓reduceDIte, c_eq, ↓reduceIte]
        rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]
        calc factor * (windowDPInt tbl m rem (j + 1) mask ell none : ℝ)
            = ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
                ((windowDPInt tbl m rem (j + 1) mask ell none : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
                (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) := by unfold factor; ring
          _ ≤ _ := ih (j + 1) mask ell none K x0 hKell hlem
      have h2 : factor * (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ) ≤
          (Fintype.card {N' // P (consMat a0 c_ne N')} : ℝ) := by
        have hne_dot : c_ne ≠ dotProduct a0 x0 := hne_c.symm
        have hP_eq : ∀ N', P (consMat a0 c_ne N') ↔
            WindowAccept tbl r_tail rem (j + 1) mask (some j) K x0 N' := fun N' => by
          simp only [P, WindowAccept, rowA_consMat_zero, colC_consMat_zero, tailMat_consMat,
            hnot, ↓reduceDIte, hne_dot, ↓reduceIte]
        rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]
        calc factor * (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ)
            = ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
                ((windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
                (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) := by unfold factor; ring
          _ ≤ _ := ih (j + 1) mask ell (some j) K x0 hKell hlem
      linarith
    calc factor * (2 : ℝ) ^ (s - m) *
          ((2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell none +
            2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell (some j) : ℕ) : ℝ)
        = ((2 ^ (s - ell) : ℕ) : ℝ) *
            (factor * ((windowDPInt tbl m rem (j + 1) mask ell none : ℝ) +
              (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ))) := by
              push_cast
              have hpow : (2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m - ell) = (2 : ℝ) ^ (s - ell) := by
                rw [← pow_add]; congr 1; omega
              calc factor * (2 : ℝ) ^ (s - m) *
                    ((2 : ℝ) ^ (m - ell) * (windowDPInt tbl m rem (j + 1) mask ell none : ℝ) +
                     (2 : ℝ) ^ (m - ell) * (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ))
                  = ((2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m - ell)) *
                      (factor * ((windowDPInt tbl m rem (j + 1) mask ell none : ℝ) +
                        (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ))) := by ring
                _ = _ := by rw [hpow]
      _ = ∑ _a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
            (factor * ((windowDPInt tbl m rem (j + 1) mask ell none : ℝ) +
              (windowDPInt tbl m rem (j + 1) mask ell (some j) : ℝ))) := by
              rw [Finset.sum_const, hcard_in, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
  | some t =>
    have hterm : ∀ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
        ∀ c0 : ZMod 2,
        factor * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ) ≤
          (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
      intro a0 ha0 c0
      have hin : a0 ∈ perpSubspace K := not_not.1 (Finset.mem_filter.1 ha0).2
      have hnot : ¬(a0 ∉ perpSubspace K) := fun h => h hin
      have hP_eq : ∀ N', P (consMat a0 c0 N') ↔
          WindowAccept tbl r_tail rem (j + 1) mask (some t) K x0 N' := fun N' => by
        simp only [P, WindowAccept, rowA_consMat_zero, tailMat_consMat, hnot, ↓reduceDIte]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]
      calc factor * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ)
          = ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
              ((windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
              (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) := by unfold factor; ring
        _ ≤ _ := ih (j + 1) mask ell (some t) K x0 hKell hlem
    calc factor * (2 : ℝ) ^ (s - m) *
          ((2 ^ (m + 1 - ell) * windowDPInt tbl m rem (j + 1) mask ell (some t) : ℕ) : ℝ)
        = ((2 ^ (s - ell) : ℕ) : ℝ) * (2 : ℝ) *
            (factor * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ)) := by
              push_cast
              have hpow : (2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m + 1 - ell) = (2 : ℝ) ^ (s - ell) * 2 := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
              calc factor * (2 : ℝ) ^ (s - m) *
                    ((2 : ℝ) ^ (m + 1 - ell) * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ))
                  = ((2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m + 1 - ell)) *
                      (factor * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ)) := by ring
                _ = _ := by rw [hpow]
      _ = ∑ _a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
            ∑ _c0 : ZMod 2, (factor * (windowDPInt tbl m rem (j + 1) mask ell (some t) : ℝ)) := by
              rw [Finset.sum_const, hcard_in, nsmul_eq_mul]
              simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
              push_cast; ring
      _ ≤ _ := Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun c0 _ => hterm a0 ha0 c0

/-- Exact inductive counting for `WindowAccept`: couples every step to `windowDPInt`. -/
lemma card_windowAccept {s : ℕ} (tbl : List (ℕ × ℕ)) (m r_tail : ℕ) (hms : m ≤ s) :
    ∀ (rem j mask ell : ℕ) (dep : Option ℕ)
      (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2),
      (pivotRows K).card = ell → ell ≤ m →
      letI := Classical.decPred (WindowAccept tbl r_tail rem j mask dep K x0)
      ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
        ((windowDPInt tbl m rem j mask ell dep : ℝ) / (2 : ℝ) ^ (rem * (m + 1))) *
        (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) ≤
        (Fintype.card {N : Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2) //
          WindowAccept tbl r_tail rem j mask dep K x0 N} : ℝ) := by
  classical
  intro rem; induction rem with
  | zero =>
    intro j mask ell dep K x0 hKell hlem
    dsimp only [windowDPInt]
    by_cases hnone : lookupTable tbl mask = none
    · simp only [hnone, Nat.cast_zero, zero_div, mul_zero, zero_mul]
      exact Nat.cast_nonneg _
    · rcases Option.ne_none_iff_exists'.1 hnone with ⟨t, hsome⟩
      cases dep with
      | none =>
        simp only [hsome, Nat.cast_zero, zero_div, mul_zero, zero_mul]
        exact Nat.cast_nonneg _
      | some d =>
        by_cases htd : t = d
        · subst htd
          have hcard_eq :
              Fintype.card {N : Matrix (Fin (r_tail + 0)) (Fin (s + 1)) (ZMod 2) //
                WindowAccept tbl r_tail 0 j mask (some t) K x0 N} =
              Fintype.card {N : Matrix (Fin r_tail) (Fin (s + 1)) (ZMod 2) //
                ∀ x ∈ K, (∀ i : Fin r_tail, dotProduct (rowA N i) x = 0) → x = 0} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun N => by
              simp only [WindowAccept, hsome, true_and])
          rw [hcard_eq]
          simp only [hsome, beq_self_eq_true, ↓reduceIte, Nat.cast_one, zero_mul, pow_zero,
            div_one, mul_one, add_zero]
          convert card_tail_fullRank K (by omega : (pivotRows K).card ≤ m)
        · have hbf : (t == d) = false := beq_false_of_ne htd
          simp only [hsome, hbf, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div,
            mul_zero, zero_mul]
          exact Nat.cast_nonneg _
  | succ rem ih =>
    intro j mask ell dep K x0 hKell hlem
    let P := WindowAccept tbl r_tail (rem + 1) j mask dep K x0
    have hsplit_card :
        Fintype.card {N : Matrix (Fin (r_tail + (rem + 1))) (Fin (s + 1)) (ZMod 2) // P N} =
        ∑ a0 : Fin s → ZMod 2, ∑ c0 : ZMod 2,
          Fintype.card {N' : Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2) // P (consMat a0 c0 N')} := by
      convert card_mat_split P
    rw [show Fintype.card {N : Matrix (Fin (r_tail + (rem + 1))) (Fin (s + 1)) (ZMod 2) //
        WindowAccept tbl r_tail (rem + 1) j mask dep K x0 N} =
        Fintype.card {N : Matrix (Fin (r_tail + (rem + 1))) (Fin (s + 1)) (ZMod 2) // P N} from
        Fintype.card_congr (Equiv.refl _)]
    rw [hsplit_card, Nat.cast_sum]
    simp_rw [Nat.cast_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K)]
    set factor : ℝ := ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
      (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) / (2 : ℝ) ^ (rem * (m + 1))
    have hpiv_ge := windowAccept_step_piv tbl m r_tail rem j mask ell dep K x0 hms hKell hlem ih
    have hmiss_ge := windowAccept_step_miss tbl m r_tail rem j mask ell dep K x0 hms hKell hlem ih
    have hlhs : ((1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail) *
        ((windowDPInt tbl m (rem + 1) j mask ell dep : ℝ) / (2 : ℝ) ^ ((rem + 1) * (m + 1))) *
        (2 : ℝ) ^ ((r_tail + (rem + 1)) * (s + 1)) =
        factor * (2 : ℝ) ^ (s - m) *
          ((if ell > 0 then (2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
            windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep else 0 : ℕ) : ℝ) +
        factor * (2 : ℝ) ^ (s - m) *
          ((Option.rec
            (2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell none +
             2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell (some j))
            (fun t => 2 ^ (m + 1 - ell) * windowDPInt tbl m rem (j + 1) mask ell (some t))
            dep : ℕ) : ℝ) := by
      have hdp_eq : windowDPInt tbl m (rem + 1) j mask ell dep =
          (if ell > 0 then (2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
            windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep else 0) +
          Option.rec
            (2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell none +
             2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell (some j))
            (fun t => 2 ^ (m + 1 - ell) * windowDPInt tbl m rem (j + 1) mask ell (some t))
            dep := by cases dep <;> rfl
      rw [hdp_eq, Nat.cast_add]
      have hpow1 : (2 : ℝ) ^ ((r_tail + (rem + 1)) * (s + 1)) =
          (2 : ℝ) ^ ((r_tail + rem) * (s + 1)) * (2 : ℝ) ^ (s + 1) := by rw [← pow_add]; congr 1; ring
      have hpow2 : (2 : ℝ) ^ ((rem + 1) * (m + 1)) =
          (2 : ℝ) ^ (rem * (m + 1)) * (2 : ℝ) ^ (m + 1) := by rw [← pow_add]; congr 1; ring
      have hpow3 : (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ (s - m) * (2 : ℝ) ^ (m + 1) := by rw [← pow_add]; congr 1; omega
      rw [hpow1, hpow2, hpow3]; unfold factor
      set C0 : ℝ := (1 : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ r_tail
      have hne1 : (2 : ℝ) ^ (rem * (m + 1)) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hlhs]
    convert add_le_add hpiv_ge hmiss_ge using 2

private lemma card_preAccept_martingale_id {s m k w ell : ℕ} (e : ℝ)
    (hk : w ≤ k) (hgt : m < ell) (hell_le_s : ell ≤ s) :
    (e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k + 1 - w)) *
      (2 : ℝ) ^ ((k + 1) * (s + 1)) =
    (((2 ^ ell - 1) * 2 ^ (s - ell) : ℕ) : ℝ) * 2 *
      ((e / (1 - (2 : ℝ)⁻¹ ^ ell) - (2 : ℝ) ^ (ell - 1) / (2 : ℝ) ^ (k - w)) *
        (2 : ℝ) ^ (k * (s + 1))) +
    ((2 ^ (s - ell) : ℕ) : ℝ) *
      ((e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k - w)) *
        (2 : ℝ) ^ (k * (s + 1))) := by
  have h1_le : 1 ≤ 2 ^ ell := Nat.one_le_pow ell 2 (by omega)
  have hcast_sub : (((2 ^ ell - 1) * 2 ^ (s - ell) : ℕ) : ℝ) =
      ((2 : ℝ) ^ ell - 1) * (2 : ℝ) ^ (s - ell) := by
    rw [Nat.cast_mul, Nat.cast_sub h1_le]; push_cast; rfl
  rw [hcast_sub]; push_cast
  have hpow_k : (2 : ℝ) ^ ((k + 1) * (s + 1)) = (2 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (k * (s + 1)) := by
    rw [← pow_add]; congr 1; ring
  have hpow_kw : (2 : ℝ) ^ (k + 1 - w) = 2 * (2 : ℝ) ^ (k - w) := by
    rw [show k + 1 - w = (k - w) + 1 by omega, pow_succ']
  have hpow_s : (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ ell * (2 : ℝ) ^ (s - ell) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hpow_l : (2 : ℝ) ^ ell = 2 * (2 : ℝ) ^ (ell - 1) := by
    conv_lhs => rw [show ell = (ell - 1) + 1 by omega, pow_succ']
  have hinv_l : (2 : ℝ)⁻¹ ^ ell = ((2 : ℝ) ^ ell)⁻¹ := inv_pow 2 ell
  have hinv_l1 : (2 : ℝ)⁻¹ ^ (ell + 1) = (2 * (2 : ℝ) ^ ell)⁻¹ := by rw [inv_pow, pow_succ']
  rw [hpow_k, hpow_kw, hpow_s, hinv_l, hinv_l1, hpow_l]
  set X : ℝ := (2 : ℝ) ^ (ell - 1)
  have hX_ge : (1 : ℝ) ≤ X := one_le_pow₀ (by norm_num)
  have hX_ne : X ≠ 0 := by positivity
  have h2kw_ne : (2 : ℝ) ^ (k - w) ≠ 0 := by positivity
  have h2x1 : (2 * X - 1 : ℝ) ≠ 0 := by linarith
  have h4x1 : (4 * X - 1 : ℝ) ≠ 0 := by linarith
  have hr1 : e / (1 - (2 * X)⁻¹) = 2 * X * e / (2 * X - 1) := by
    have h1 : (1 : ℝ) - (2 * X)⁻¹ = (2 * X - 1) / (2 * X) := by field_simp [hX_ne]
    rw [h1, div_div_eq_mul_div]; ring
  have hr2 : e / (1 - (2 * (2 * X))⁻¹) = 4 * X * e / (4 * X - 1) := by
    have h2 : (1 : ℝ) - (2 * (2 * X))⁻¹ = (4 * X - 1) / (4 * X) := by field_simp [hX_ne]; ring
    rw [h2, div_div_eq_mul_div]; ring
  rw [hr1, hr2]
  have hmain : (4 * X * e / (4 * X - 1) - 2 * X / (2 * (2 : ℝ) ^ (k - w))) * (2 * (2 * X)) =
      (2 * X - 1) * 2 * (2 * X * e / (2 * X - 1) - X / (2 : ℝ) ^ (k - w)) +
      (4 * X * e / (4 * X - 1) - 2 * X / (2 : ℝ) ^ (k - w)) := by
    have hA : (2 * X - 1) * (2 * X * e / (2 * X - 1)) = 2 * X * e := mul_div_cancel₀ _ h2x1
    have hB : (4 * X - 1) * (4 * X * e / (4 * X - 1)) = 4 * X * e := mul_div_cancel₀ _ h4x1
    have hC : 2 * X / (2 * (2 : ℝ) ^ (k - w)) * (2 * (2 * X)) = 2 * (2 * X - 1) * (X / (2 : ℝ) ^ (k - w)) +
        2 * X / (2 : ℝ) ^ (k - w) := by field_simp [h2kw_ne]; ring
    have hD : 4 * X * e / (4 * X - 1) * (2 * (2 * X)) =
        2 * ((2 * X - 1) * (2 * X * e / (2 * X - 1))) + 4 * X * e / (4 * X - 1) := by
      rw [hA]; apply mul_left_cancel₀ h4x1
      calc (4 * X - 1) * (4 * X * e / (4 * X - 1) * (2 * (2 * X)))
          = ((4 * X - 1) * (4 * X * e / (4 * X - 1))) * (2 * (2 * X)) := by ring
        _ = (4 * X * e) * (2 * (2 * X)) := by rw [hB]
        _ = (4 * X - 1) * (2 * (2 * X * e)) + (4 * X * e) := by ring
        _ = (4 * X - 1) * (2 * (2 * X * e)) + (4 * X - 1) * (4 * X * e / (4 * X - 1)) := by rw [hB]
        _ = (4 * X - 1) * (2 * (2 * X * e) + 4 * X * e / (4 * X - 1)) := by ring
    linarith
  calc (4 * X * e / (4 * X - 1) - 2 * X / (2 * (2 : ℝ) ^ (k - w))) *
        (2 * (2 * X) * (2 : ℝ) ^ (s - ell) * (2 : ℝ) ^ (k * (s + 1)))
      = ((4 * X * e / (4 * X - 1) - 2 * X / (2 * (2 : ℝ) ^ (k - w))) * (2 * (2 * X))) *
          ((2 : ℝ) ^ (s - ell) * (2 : ℝ) ^ (k * (s + 1))) := by ring
    _ = ((2 * X - 1) * 2 * (2 * X * e / (2 * X - 1) - X / (2 : ℝ) ^ (k - w)) +
          (4 * X * e / (4 * X - 1) - 2 * X / (2 : ℝ) ^ (k - w))) *
          ((2 : ℝ) ^ (s - ell) * (2 : ℝ) ^ (k * (s + 1))) := by rw [hmain]
    _ = _ := by ring

/-- **5-Line Exact Martingale Lower Bound for `PreAccept`**:
for any `k ≥ w` (`w ≥ 1`), `m ≤ ell ≤ s`, with `e = windowRateQ tbl m w * (1 - 2^(-(m+1)))`
and `windowRateQ tbl m w ≤ 1/2`:
`((e / (1 - 2^(-(ell + 1)))) - 2^ell / 2^(k - w)) * 2^(k * (s + 1)) ≤ card {N | PreAccept ... N}`! -/
lemma card_preAccept {s : ℕ} (tbl : List (ℕ × ℕ)) (m w : ℕ)
    (_hw1 : 1 ≤ w) (hms : m ≤ s) (hRate_le : (windowRateQ tbl m w : ℝ) ≤ 1 / 2) :
    let e : ℝ := (windowRateQ tbl m w : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (m + 1))
    ∀ (k : ℕ), w ≤ k →
      ∀ (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2),
        m ≤ (pivotRows K).card →
        let ell := (pivotRows K).card
        letI := Classical.decPred (PreAccept tbl m w k K x0)
        (e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k - w)) *
          (2 : ℝ) ^ (k * (s + 1)) ≤
          (Fintype.card {N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2) //
            PreAccept tbl m w k K x0 N} : ℝ) := by
  classical
  intro e k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro K x0 hKm
    set ell := (pivotRows K).card
    have he_le1 : e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) ≤ 1 := by
      by_cases heq : ell = m
      · rw [heq]; unfold e
        rw [mul_div_cancel_right₀ _ (one_sub_half_pow_pos m).ne']; linarith
      · have hden_ge : (1 : ℝ) / 2 ≤ 1 - (2 : ℝ)⁻¹ ^ (ell + 1) := by
          have : (2 : ℝ)⁻¹ ^ (ell + 1) ≤ (2 : ℝ)⁻¹ := by
            rw [pow_succ']
            calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ ell ≤ (2 : ℝ)⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
              _ = (2 : ℝ)⁻¹ := mul_one _
          linarith
        have he_le_half : e ≤ 1 / 2 := by
          unfold e
          have h1 : 1 - (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := by
            have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
            linarith
          have hrate_nn : (0 : ℝ) ≤ (windowRateQ tbl m w : ℝ) := by unfold windowRateQ; positivity
          calc (windowRateQ tbl m w : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (m + 1))
              ≤ (windowRateQ tbl m w : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hrate_nn
            _ ≤ 1 / 2 := by linarith
        rw [div_le_one (by linarith)]; linarith
    have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
    have hnonpos : (e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (w - w)) *
        (2 : ℝ) ^ (w * (s + 1)) ≤ 0 := by
      rw [Nat.sub_self, pow_zero, div_one]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact le_trans hnonpos (Nat.cast_nonneg _)
  | succ k hk ih =>
    intro K x0 hKm
    set ell := (pivotRows K).card
    by_cases heq : ell = m
    · have hPre_eq : ∀ N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2),
          PreAccept tbl m w (k + 1) K x0 N ↔
            WindowAccept tbl (k + 1 - w) w 0 0 none K x0 (castRows (show k + 1 = k + 1 - w + w by omega) N) := by
        intro N; simp only [PreAccept, show w ≤ k + 1 by omega, ↓reduceDIte, show (pivotRows K).card = m from heq, ↓reduceIte]
      let eCast : {N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) // PreAccept tbl m w (k + 1) K x0 N} ≃
          {N' : Matrix (Fin (k + 1 - w + w)) (Fin (s + 1)) (ZMod 2) //
            WindowAccept tbl (k + 1 - w) w 0 0 none K x0 N'} :=
        { toFun := fun ⟨N, hN⟩ => ⟨castRows (show k + 1 = k + 1 - w + w by omega) N, (hPre_eq N).1 hN⟩
          invFun := fun ⟨N', hN'⟩ => ⟨castRows (show k + 1 - w + w = k + 1 by omega) N', (hPre_eq _).2 (by
            have : castRows (show k + 1 = k + 1 - w + w by omega)
                (castRows (show k + 1 - w + w = k + 1 by omega) N') = N' := by ext r c; simp [castRows]
            rwa [this])⟩
          left_inv := fun ⟨N, _⟩ => Subtype.ext (by ext r c; simp [castRows])
          right_inv := fun ⟨N', _⟩ => Subtype.ext (by ext r c; simp [castRows]) }
      rw [Fintype.card_congr eCast]
      have hwin := card_windowAccept tbl m (k + 1 - w) hms w 0 0 m none K x0 heq (le_refl m)
      have hrate_eq : (windowDPInt tbl m w 0 0 m none : ℝ) / (2 : ℝ) ^ (w * (m + 1)) =
          (windowRateQ tbl m w : ℝ) := by unfold windowRateQ; push_cast; rfl
      rw [hrate_eq] at hwin
      have hphi_m : e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) = (windowRateQ tbl m w : ℝ) := by
        rw [heq]; unfold e; exact mul_div_cancel_right₀ _ (one_sub_half_pow_pos m).ne'
      have hpow_k_eq : (2 : ℝ) ^ ((k + 1 - w + w) * (s + 1)) = (2 : ℝ) ^ ((k + 1) * (s + 1)) := by
        congr 1; congr 1; omega
      rw [hpow_k_eq] at hwin
      dsimp only; rw [hphi_m, heq]
      have hsub_le : (windowRateQ tbl m w : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1 - w) ≤
          (1 - (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1 - w)) * (windowRateQ tbl m w : ℝ) := by
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1 - w) := by positivity
        nlinarith
      calc ((windowRateQ tbl m w : ℝ) - (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1 - w)) *
              (2 : ℝ) ^ ((k + 1) * (s + 1))
          ≤ ((1 - (2 : ℝ) ^ m / (2 : ℝ) ^ (k + 1 - w)) * (windowRateQ tbl m w : ℝ)) *
              (2 : ℝ) ^ ((k + 1) * (s + 1)) := mul_le_mul_of_nonneg_right hsub_le (by positivity)
        _ ≤ _ := hwin
    · have hgt : m < ell := lt_of_le_of_ne hKm (Ne.symm heq)
      have hle_k1 : w ≤ k + 1 := by omega
      have hell_le_s : ell ≤ s := by have := Finset.card_le_univ (pivotRows K); simpa [ell] using this
      let P := PreAccept tbl m w (k + 1) K x0
      have hsplit_card :
          Fintype.card {N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2) // P N} =
          ∑ a0 : Fin s → ZMod 2, ∑ c0 : ZMod 2,
            Fintype.card {N' : Matrix (Fin k) (Fin (s + 1)) (ZMod 2) // P (consMat a0 c0 N')} := by
        convert card_mat_split P
      rw [show Fintype.card {N // PreAccept tbl m w (k + 1) K x0 N} =
          Fintype.card {N // P N} from Fintype.card_congr (Equiv.refl _)]
      rw [hsplit_card, Nat.cast_sum]; simp_rw [Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K)]
      obtain ⟨hcard_in, hcard_out⟩ := card_filter_perp_pair K (rfl : (pivotRows K).card = ell)
      have hpiv :
          (((2 ^ ell - 1) * 2 ^ (s - ell) : ℕ) : ℝ) * 2 *
            ((e / (1 - (2 : ℝ)⁻¹ ^ ell) - (2 : ℝ) ^ (ell - 1) / (2 : ℝ) ^ (k - w)) *
              (2 : ℝ) ^ (k * (s + 1))) ≤
          ∑ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K),
            ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
        calc (((2 ^ ell - 1) * 2 ^ (s - ell) : ℕ) : ℝ) * 2 *
              ((e / (1 - (2 : ℝ)⁻¹ ^ ell) - (2 : ℝ) ^ (ell - 1) / (2 : ℝ) ^ (k - w)) *
                (2 : ℝ) ^ (k * (s + 1)))
            = ∑ _a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => a0 ∉ perpSubspace K),
                ∑ _c0 : ZMod 2,
                  ((e / (1 - (2 : ℝ)⁻¹ ^ ell) - (2 : ℝ) ^ (ell - 1) / (2 : ℝ) ^ (k - w)) *
                    (2 : ℝ) ^ (k * (s + 1))) := by
                  dsimp only [ell]
                  simp [hcard_out, Finset.sum_const, nsmul_eq_mul, ZMod.card, mul_assoc]
          _ ≤ _ := by
                refine Finset.sum_le_sum fun a0 ha0 => Finset.sum_le_sum fun c0 _ => ?_
                have hnot : a0 ∉ perpSubspace K := (Finset.mem_filter.1 ha0).2
                have hK' : (pivotRows (K ⊓ LinearMap.ker (dotLin a0))).card = ell - 1 := by
                  have := card_ker_hyperplane K hnot; omega
                have hih := ih (K ⊓ LinearMap.ker (dotLin a0))
                  (x0 + (exists_affine_lift K x0 hnot c0).choose) (by omega)
                dsimp only at hih; rw [hK', show ell - 1 + 1 = ell by omega] at hih
                have hP_eq : ∀ N', P (consMat a0 c0 N') ↔
                    PreAccept tbl m w k (K ⊓ LinearMap.ker (dotLin a0))
                      (x0 + (exists_affine_lift K x0 hnot c0).choose) N' := fun N' => by
                  simp only [P, PreAccept, hle_k1, ↓reduceDIte, show (pivotRows K).card ≠ m from heq,
                    ↓reduceIte, rowA_consMat_zero, colC_consMat_zero, tailMat_consMat, hnot, not_false_eq_true]
                rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]; exact hih
      have hmiss :
          ((2 ^ (s - ell) : ℕ) : ℝ) *
            ((e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k - w)) *
              (2 : ℝ) ^ (k * (s + 1))) ≤
          ∑ a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
            ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) := by
        calc ((2 ^ (s - ell) : ℕ) : ℝ) *
              ((e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k - w)) *
                (2 : ℝ) ^ (k * (s + 1)))
            = ∑ _a0 ∈ Finset.univ.filter (fun a0 : Fin s → ZMod 2 => ¬a0 ∉ perpSubspace K),
                ((e / (1 - (2 : ℝ)⁻¹ ^ (ell + 1)) - (2 : ℝ) ^ ell / (2 : ℝ) ^ (k - w)) *
                  (2 : ℝ) ^ (k * (s + 1))) := by rw [Finset.sum_const, hcard_in, nsmul_eq_mul]
          _ ≤ _ := by
                refine Finset.sum_le_sum fun a0 ha0 => ?_
                have hin : a0 ∈ perpSubspace K := not_not.1 (Finset.mem_filter.1 ha0).2
                have hnot : ¬(a0 ∉ perpSubspace K) := fun h => h hin
                set c_eq := dotProduct a0 x0
                have hsingle : (Fintype.card {N' // P (consMat a0 c_eq N')} : ℝ) ≤
                    ∑ c0 : ZMod 2, (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ) :=
                  Finset.single_le_sum (f := fun c0 : ZMod 2 => (Fintype.card {N' // P (consMat a0 c0 N')} : ℝ))
                    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c_eq)
                have hP_eq : ∀ N', P (consMat a0 c_eq N') ↔ PreAccept tbl m w k K x0 N' := fun N' => by
                  simp only [P, PreAccept, hle_k1, ↓reduceDIte, show (pivotRows K).card ≠ m from heq,
                    ↓reduceIte, rowA_consMat_zero, colC_consMat_zero, tailMat_consMat, hnot, c_eq]
                refine le_trans ?_ hsingle
                rw [Fintype.card_congr (Equiv.subtypeEquivRight hP_eq)]
                exact ih K x0 hKm
      rw [card_preAccept_martingale_id e hk hgt hell_le_s]; linarith

/-! ### Relative Pivots & Relative First Departure -/

/-- Relative pivot rows of an `r × (s + 1)` matrix `N` with respect to a kernel subspace `K`. -/
noncomputable def relPivots {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun r : Fin k =>
    ∃ x ∈ K, (∀ r' : Fin k, r' < r → dotProduct (rowA N r') x = 0) ∧ dotProduct (rowA N r) x ≠ 0

/-- Relative first departure of `colC N` from `colSpan(rowA N)` at row `d`, starting from affine
coset `x0 + K`. -/
def IsRelDep {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2)
    (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)) (d : Fin k) : Prop :=
  (∃ y ∈ K, ∀ r' : Fin k, r' < d → dotProduct (rowA N r') (x0 + y) = colC N r') ∧
  (∀ y ∈ K, (∀ r' : Fin k, r' < d → dotProduct (rowA N r') (x0 + y) = colC N r') →
    dotProduct (rowA N d) (x0 + y) ≠ colC N d)

lemma mem_relPivots_zero_iff {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2)) :
    (0 : Fin (k + 1)) ∈ relPivots K N ↔ rowA N 0 ∉ perpSubspace K := by
  classical
  simp only [relPivots, Finset.mem_filter, Finset.mem_univ, true_and, mem_perpSubspace_iff]
  constructor
  · rintro ⟨x, hx, _, hne⟩ hall; exact hne (hall x hx)
  · intro h; push Not at h; rcases h with ⟨x, hx, hne⟩
    exact ⟨x, hx, fun r' hr' => absurd hr' (Fin.not_lt_zero r'), hne⟩

lemma mem_relPivots_succ_iff {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2)) (r : Fin k) :
    r.succ ∈ relPivots K N ↔ r ∈ relPivots (K ⊓ LinearMap.ker (dotLin (rowA N 0))) (tailMat N) := by
  classical
  simp only [relPivots, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf,
    LinearMap.mem_ker, dotLin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨x, hx, hlt, hne⟩
    refine ⟨x, ⟨hx, hlt 0 (Fin.succ_pos r)⟩, fun r' hr' => ?_, hne⟩
    exact hlt r'.succ (Fin.succ_lt_succ_iff.2 hr')
  · rintro ⟨x, ⟨hx, h0⟩, hlt, hne⟩
    refine ⟨x, hx, fun r' => ?_, hne⟩
    refine Fin.cases (fun _ => h0) (fun i hi => hlt i (Fin.succ_lt_succ_iff.1 hi)) r'

lemma isRelDep_succ_of_not_perp {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (x0 : Fin s → ZMod 2) (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2))
    {u : Fin s → ZMod 2} (huK : u ∈ K) (hu0 : dotProduct (rowA N 0) (x0 + u) = colC N 0)
    (d : Fin k) (hd : IsRelDep (K ⊓ LinearMap.ker (dotLin (rowA N 0))) (x0 + u) (tailMat N) d) :
    IsRelDep K x0 N d.succ := by
  rcases hd with ⟨⟨y, hy, hylt⟩, hne⟩
  constructor
  · refine ⟨u + y, K.add_mem huK hy.1, fun r' => ?_⟩
    refine Fin.cases (fun _ => ?_) (fun i hi => ?_) r'
    · have hy0 : dotProduct (rowA N 0) y = 0 := hy.2
      rw [← add_assoc, dotProduct_add, hu0, hy0, add_zero]
    · rw [← add_assoc]; exact hylt i (Fin.succ_lt_succ_iff.1 hi)
  · intro y hy hlt
    have hy0 : dotProduct (rowA N 0) (x0 + y) = colC N 0 := hlt 0 (Fin.succ_pos d)
    have hdiff_ker : y - u ∈ K ⊓ LinearMap.ker (dotLin (rowA N 0)) := by
      refine ⟨K.sub_mem hy huK, ?_⟩
      change dotProduct (rowA N 0) (y - u) = 0
      have h1 : dotProduct (rowA N 0) (x0 + y) = dotProduct (rowA N 0) (x0 + u) := hy0.trans hu0.symm
      rw [dotProduct_add, dotProduct_add] at h1
      have h2 := add_left_cancel h1
      rw [dotProduct_sub, h2, sub_self]
    have hsum_eq : x0 + u + (y - u) = x0 + y := by abel
    have hlt' : ∀ i : Fin k, i < d → dotProduct (rowA (tailMat N) i) (x0 + u + (y - u)) = colC (tailMat N) i := by
      intro i hi; rw [hsum_eq]; exact hlt i.succ (Fin.succ_lt_succ_iff.2 hi)
    have hres := hne (y - u) hdiff_ker hlt'
    rwa [hsum_eq] at hres

lemma isRelDep_succ_of_perp {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (x0 : Fin s → ZMod 2) (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2))
    (hperp : rowA N 0 ∈ perpSubspace K) (hc0 : colC N 0 = dotProduct (rowA N 0) x0)
    (d : Fin k) (hd : IsRelDep K x0 (tailMat N) d) :
    IsRelDep K x0 N d.succ := by
  rcases hd with ⟨⟨y, hy, hylt⟩, hne⟩
  constructor
  · refine ⟨y, hy, fun r' => ?_⟩
    refine Fin.cases (fun _ => ?_) (fun i hi => hylt i (Fin.succ_lt_succ_iff.1 hi)) r'
    rw [dotProduct_add, hperp y hy, add_zero, hc0]
  · intro y hy hlt
    exact hne y hy fun i hi => hlt i.succ (Fin.succ_lt_succ_iff.2 hi)

lemma isRelDep_zero_of_perp {k s : ℕ} (K : Submodule (ZMod 2) (Fin s → ZMod 2))
    (x0 : Fin s → ZMod 2) (N : Matrix (Fin (k + 1)) (Fin (s + 1)) (ZMod 2))
    (hperp : rowA N 0 ∈ perpSubspace K) (hc0 : colC N 0 ≠ dotProduct (rowA N 0) x0) :
    IsRelDep K x0 N 0 := by
  refine ⟨⟨0, K.zero_mem, fun r' hr' => absurd hr' (Fin.not_lt_zero r')⟩, fun y hy _ => ?_⟩
  rw [dotProduct_add, hperp y hy, add_zero]; exact hc0.symm

end

end C4aCapSet
