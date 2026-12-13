module

public import CapSetLowerBound.WalkDPAndLiveBad

/-!
# Transfer-Matrix Closed-Walk Trace Identity, `KUnwindowed`/`KBad1D` Soundness, and 1D Inclusion-Exclusion

Proves `sum_closedWalks_eq_trace`, bounds `K_exact` from above and below via `computeKUnwindowedUp`
and `computeKUnwindowedDown`, and establishes `K0_1d_incl_excl_le_K_exact`.
-/

@[expose] public section

namespace C4aCapSet

section
/-! ## Section 1: Exact Closed-Walk Sum as a 28-Step Transfer-Matrix Trace -/

/-- Exact real matrix chain over `k` steps `0..k-1` with per-step matrices `M : Fin 28 → Mat2R`. -/
noncomputable def matChainR (M : Fin 28 → Mat2R) : (k : Nat) → k ≤ 28 → Mat2R
  | 0, _ => matId
  | k + 1, hk => matMul (matChainR M k (by omega)) (M ⟨k, hk⟩)

section
open Classical

private lemma prefixWalk_sum_eq_matChainR
    (P : Fin 28 → Fin 27 → Prop) [∀ t, DecidablePred (P t)]
    (W : Fin 28 → Fin 27 → ℝ) :
    let M (t : Fin 28) : Mat2R := fun p q =>
      ∑ i : Fin 27, if P t i ∧ rowSrcBool (isLayoutB t) i = p ∧ rowTgtBool (isLayoutB t) i = q
        then W t i else 0
    ∀ (k : Nat) (hk : k ≤ 28) (p0 pk : Bool),
      (∑ w : Fin k → Fin 27,
        if (∀ j : Fin k, P ⟨j.1, by omega⟩ (w j)) ∧
           (if h0 : k = 0 then p0 = pk
            else rowSrcBool (isLayoutB ⟨0, by omega⟩) (w ⟨0, by omega⟩) = p0 ∧
                 rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (w ⟨k - 1, by omega⟩) = pk ∧
                 ∀ (j : Fin k) (hj : j.1 + 1 < k),
                   rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (w j) =
                     rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (w ⟨j.1 + 1, hj⟩))
        then ∏ j : Fin k, W ⟨j.1, by omega⟩ (w j) else 0) =
      matChainR M k hk p0 pk := by
  intro M k
  induction k with
  | zero =>
    intro _ p0 pk
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 27)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact Fin.elim0 j
    rw [huniv, Finset.sum_singleton]
    simp [matChainR, matId]
  | succ k ih =>
    intro hk p0 pk
    let eSnoc : (Fin (k + 1) → Fin 27) ≃ (Fin k → Fin 27) × Fin 27 :=
      { toFun := fun w => (fun j => w ⟨j.1, by omega⟩, w ⟨k, by omega⟩)
        invFun := fun p j => if hj : j.1 < k then p.1 ⟨j.1, hj⟩ else p.2
        left_inv := fun w => funext fun j => by
          dsimp only; split_ifs with hj
          · rfl
          · congr 1; exact Fin.ext (by dsimp; omega)
        right_inv := fun ⟨u, i⟩ => Prod.ext (funext fun j => by simp [j.isLt]) (by simp) }
    rw [← Equiv.sum_comp eSnoc.symm, Fintype.sum_prod_type]
    unfold matChainR matMul
    simp_rw [← ih (by omega) p0]
    by_cases hk0 : k = 0
    · subst hk0
      have huniv0 : (Finset.univ : Finset (Fin 0 → Fin 27)) = {Fin.elim0} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact Fin.elim0 j
      rw [huniv0]; simp only [Finset.sum_singleton]
      have hprod1 : ∀ i : Fin 27,
          ∏ j : Fin (0 + 1), W ⟨j.1, by omega⟩ (eSnoc.symm (Fin.elim0, i) j) =
          W ⟨0, by omega⟩ (eSnoc.symm (Fin.elim0, i) ⟨0, by omega⟩) := fun i => Fin.prod_univ_one _
      simp_rw [hprod1]
      have hlhs : ∀ i : Fin 27,
          (if (∀ j : Fin 1, P ⟨j.1, by omega⟩ (eSnoc.symm (Fin.elim0, i) j)) ∧
              rowSrcBool (isLayoutB ⟨0, by omega⟩) (eSnoc.symm (Fin.elim0, i) ⟨0, by omega⟩) = p0 ∧
              rowTgtBool (isLayoutB ⟨0, by omega⟩) (eSnoc.symm (Fin.elim0, i) ⟨0, by omega⟩) = pk ∧
              ∀ (j : Fin 1) (hj : j.1 + 1 < 1),
                rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (eSnoc.symm (Fin.elim0, i) j) =
                  rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (eSnoc.symm (Fin.elim0, i) ⟨j.1 + 1, hj⟩)
           then W ⟨0, by omega⟩ (eSnoc.symm (Fin.elim0, i) ⟨0, by omega⟩) else 0) =
          if P ⟨0, by omega⟩ i ∧ rowSrcBool (isLayoutB ⟨0, by omega⟩) i = p0 ∧
             rowTgtBool (isLayoutB ⟨0, by omega⟩) i = pk
          then W ⟨0, by omega⟩ i else 0 := by
        intro i
        have he : eSnoc.symm (Fin.elim0, i) ⟨0, by omega⟩ = i := by simp [eSnoc]
        have hP : (∀ j : Fin 1, P ⟨j.1, by omega⟩ (eSnoc.symm (Fin.elim0, i) j)) ↔ P ⟨0, by omega⟩ i := by
          constructor
          · intro h; have h0 := h ⟨0, by omega⟩; rw [he] at h0; exact h0
          · intro h j; have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
            subst hj; rw [he]; exact h
        rw [he]; simp only [hP, show ∀ (j : Fin 1), ¬(j.1 + 1 < 1) by intro j; omega,
          IsEmpty.forall_iff, forall_const, and_true]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl fun i _ => hlhs i]
      have hrhs : ∑ b : Bool, (if p0 = b then (1 : ℝ) else 0) * M ⟨0, by omega⟩ b pk =
          M ⟨0, by omega⟩ p0 pk := by
        rw [Finset.sum_eq_single p0]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ p0) h
      have h0eq : ∑ b : Bool,
          (if (∀ j : Fin 0, P ⟨j.1, by omega⟩ (Fin.elim0 j)) ∧ p0 = b
           then ∏ j : Fin 0, W ⟨j.1, by omega⟩ (Fin.elim0 j) else 0) * M ⟨0, by omega⟩ b pk =
          ∑ b : Bool, (if p0 = b then (1 : ℝ) else 0) * M ⟨0, by omega⟩ b pk :=
        Finset.sum_congr rfl fun b _ => by simp
      rw [h0eq, hrhs]
    · have hrhs : ∑ b : Bool,
          (∑ u : Fin k → Fin 27,
            if (∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧
               rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
               rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) = b ∧
               ∀ (j : Fin k) (hj : j.1 + 1 < k),
                 rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                   rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)
            then ∏ j : Fin k, W ⟨j.1, by omega⟩ (u j) else 0) * M ⟨k, hk⟩ b pk =
          ∑ u : Fin k → Fin 27, ∑ i : Fin 27,
            if ((∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧ P ⟨k, hk⟩ i) ∧
               rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
               rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk ∧
               (∀ (j : Fin k) (hj : j.1 + 1 < k),
                 rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                   rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)) ∧
               rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) =
                 rowSrcBool (isLayoutB ⟨k, hk⟩) i
            then (∏ j : Fin k, W ⟨j.1, by omega⟩ (u j)) * W ⟨k, hk⟩ i else 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single (rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩))]
        · dsimp only [M]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hU : (∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧
              rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
              ∀ (j : Fin k) (hj : j.1 + 1 < k),
                rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                  rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)
          · by_cases hI : P ⟨k, hk⟩ i ∧
                rowSrcBool (isLayoutB ⟨k, hk⟩) i =
                  rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) ∧
                rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk
            · simp [hU, hI, eq_comm]
            · have hnot : ¬(((∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧ P ⟨k, hk⟩ i) ∧
                  rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
                  rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk ∧
                  (∀ (j : Fin k) (hj : j.1 + 1 < k),
                    rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                      rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)) ∧
                  rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) =
                    rowSrcBool (isLayoutB ⟨k, hk⟩) i) := fun h =>
                hI ⟨h.1.2, h.2.2.2.2.symm, h.2.2.1⟩
              simp only [hnot, ↓reduceIte]
              have hI' : ¬(P ⟨k, hk⟩ i ∧
                  rowSrcBool (isLayoutB ⟨k, hk⟩) i =
                    rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) ∧
                  rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk) := hI
              simp [hI']
          · have hL0 : (if (∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧
                  rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
                  rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) =
                    rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) ∧
                  ∀ (j : Fin k) (hj : j.1 + 1 < k),
                    rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                      rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)
                then ∏ j : Fin k, W ⟨j.1, by omega⟩ (u j) else 0) = 0 :=
              ite_eq_right_iff.2 fun h => absurd ⟨h.1, h.2.1, h.2.2.2⟩ hU
            have hR0 : (if ((∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧ P ⟨k, hk⟩ i) ∧
                  rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
                  rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk ∧
                  (∀ (j : Fin k) (hj : j.1 + 1 < k),
                    rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                      rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)) ∧
                  rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) =
                    rowSrcBool (isLayoutB ⟨k, hk⟩) i
                then (∏ j : Fin k, W ⟨j.1, by omega⟩ (u j)) * W ⟨k, hk⟩ i else 0) = 0 :=
              ite_eq_right_iff.2 fun h => absurd ⟨h.1.1, h.2.1, h.2.2.2.1⟩ hU
            rw [hL0, hR0, zero_mul]
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hk0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      rw [hrhs]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∏ j : Fin (k + 1), W ⟨j.1, by omega⟩ (eSnoc.symm (u, i) j) =
          (∏ j : Fin k, W ⟨j.1, by omega⟩ (u j)) * W ⟨k, hk⟩ i := by
        rw [Fin.prod_univ_castSucc]; congr 1
        · refine Finset.prod_congr rfl fun j _ => by simp [eSnoc, j.isLt]
        · simp [eSnoc]
      have hcond :
          ((∀ j : Fin (k + 1), P ⟨j.1, by omega⟩ (eSnoc.symm (u, i) j)) ∧
            rowSrcBool (isLayoutB ⟨0, by omega⟩) (eSnoc.symm (u, i) ⟨0, by omega⟩) = p0 ∧
            rowTgtBool (isLayoutB ⟨k, hk⟩) (eSnoc.symm (u, i) ⟨k, by omega⟩) = pk ∧
            ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
              rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (eSnoc.symm (u, i) j) =
                rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (eSnoc.symm (u, i) ⟨j.1 + 1, hj⟩)) ↔
          (((∀ j : Fin k, P ⟨j.1, by omega⟩ (u j)) ∧ P ⟨k, hk⟩ i) ∧
            rowSrcBool (isLayoutB ⟨0, by omega⟩) (u ⟨0, by omega⟩) = p0 ∧
            rowTgtBool (isLayoutB ⟨k, hk⟩) i = pk ∧
            (∀ (j : Fin k) (hj : j.1 + 1 < k),
              rowTgtBool (isLayoutB ⟨j.1, by omega⟩) (u j) =
                rowSrcBool (isLayoutB ⟨j.1 + 1, by omega⟩) (u ⟨j.1 + 1, hj⟩)) ∧
            rowTgtBool (isLayoutB ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) =
              rowSrcBool (isLayoutB ⟨k, hk⟩) i) := by
        have h0 : eSnoc.symm (u, i) ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
          simp [eSnoc, show 0 < k by omega]
        have hlast : eSnoc.symm (u, i) ⟨k, by omega⟩ = i := by simp [eSnoc]
        rw [h0, hlast]
        constructor
        · rintro ⟨hP, hsrc, htgt, hadj⟩
          refine ⟨⟨fun j => by simpa [eSnoc, j.isLt] using hP ⟨j.1, by omega⟩,
                   by simpa [eSnoc] using hP ⟨k, by omega⟩⟩, hsrc, htgt, ?_, ?_⟩
          · intro j hj
            simpa [eSnoc, j.isLt, hj] using hadj ⟨j.1, by omega⟩ (by dsimp; omega)
          · simpa [eSnoc, show k - 1 < k by omega, show k - 1 + 1 = k by omega] using
              hadj ⟨k - 1, by omega⟩ (by dsimp; omega)
        · rintro ⟨⟨hPu, hPi⟩, hsrc, htgt, hadj, hlink⟩
          refine ⟨fun j => ?_, hsrc, htgt, fun j hj => ?_⟩
          · by_cases hjk : j.1 < k
            · simpa [eSnoc, hjk] using hPu ⟨j.1, hjk⟩
            · have heq : j.1 = k := by omega
              have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
              rw [hj_eq]; simpa [eSnoc] using hPi
          · by_cases hjk1 : j.1 + 1 < k
            · simpa [eSnoc, show j.1 < k by omega, hjk1] using hadj ⟨j.1, by omega⟩ hjk1
            · have heq : j.1 = k - 1 := by omega
              have hL : eSnoc.symm (u, i) j = u ⟨k - 1, by omega⟩ := by
                simp only [eSnoc, Equiv.coe_fn_symm_mk, show j.1 < k by omega, ↓reduceDIte]
                congr 1; exact Fin.ext heq
              have hR : eSnoc.symm (u, i) ⟨j.1 + 1, hj⟩ = i := by
                simp only [eSnoc, Equiv.coe_fn_symm_mk, show ¬(j.1 + 1 < k) by omega, ↓reduceDIte]
              have hidx1 : (⟨j.1, by omega⟩ : Fin 28) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hidx2 : (⟨j.1 + 1, by omega⟩ : Fin 28) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
              rw [hL, hR, hidx1, hidx2]; exact hlink
      rw [hprod]; simp only [hcond]

/-- Exact real closed-walk sum equals trace of 28-step transfer matrix chain! -/
theorem sum_closedWalks_eq_trace
    (P : Fin 28 → Fin 27 → Prop) [∀ t, DecidablePred (P t)]
    (W : Fin 28 → Fin 27 → ℝ) :
    let M (t : Fin 28) : Mat2R := fun p q =>
      ∑ i : Fin 27, if P t i ∧ rowSrcBool (isLayoutB t) i = p ∧ rowTgtBool (isLayoutB t) i = q
        then W t i else 0
    (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ ∀ t : Fin 28, P t (w t) then ∏ t : Fin 28, W t (w t) else 0) =
      matChainR M 28 (le_refl 28) false false + matChainR M 28 (le_refl 28) true true := by
  intro M
  have hprefix := prefixWalk_sum_eq_matChainR P W
  rw [← hprefix 28 (le_refl 28) false false, ← hprefix 28 (le_refl 28) true true,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hcl : isClosedWalk w ↔
      (rowTgtBool (isLayoutB ⟨27, by decide⟩) (w ⟨27, by decide⟩) =
        rowSrcBool (isLayoutB ⟨0, by decide⟩) (w ⟨0, by decide⟩)) ∧
      ∀ (j : Fin 28) (hj : j.1 + 1 < 28),
        rowTgtBool (isLayoutB j) (w j) = rowSrcBool (isLayoutB ⟨j.1 + 1, hj⟩) (w ⟨j.1 + 1, hj⟩) := by
    rw [isClosedWalk_iff_bool]
    constructor
    · intro h
      refine ⟨by simpa [nextStep] using h ⟨27, by decide⟩, fun j hj => ?_⟩
      have hn : nextStep j = ⟨j.1 + 1, hj⟩ := Fin.ext (by dsimp [nextStep]; exact Nat.mod_eq_of_lt hj)
      simpa [hn] using h j
    · rintro ⟨hwrap, hmid⟩ t
      by_cases ht : t.1 + 1 < 28
      · have hn : nextStep t = ⟨t.1 + 1, ht⟩ := Fin.ext (by dsimp [nextStep]; exact Nat.mod_eq_of_lt ht)
        simpa [hn] using hmid t ht
      · have ht27 : t = ⟨27, by decide⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
        subst ht27; simpa [nextStep] using hwrap
  simp only [show (28 : Nat) ≠ 0 by decide, ↓reduceDIte, Fin.eta]
  rw [hcl]
  by_cases hP : ∀ t : Fin 28, P t (w t)
  · by_cases hM : ∀ (j : Fin 28) (hj : j.1 + 1 < 28),
        rowTgtBool (isLayoutB j) (w j) = rowSrcBool (isLayoutB ⟨j.1 + 1, hj⟩) (w ⟨j.1 + 1, hj⟩)
    · cases hs0 : rowSrcBool (isLayoutB ⟨0, by decide⟩) (w ⟨0, by decide⟩) <;>
      cases ht27 : rowTgtBool (isLayoutB ⟨27, by decide⟩) (w ⟨27, by decide⟩)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨rfl, hM⟩, hP⟩),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hP, rfl, rfl, hM⟩),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h1, _⟩; exact Bool.false_ne_true h1)),
            add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨⟨h1, _⟩, _⟩; exact Bool.false_ne_true h1.symm)),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, _, h1, _⟩; exact Bool.false_ne_true h1.symm)),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h1, _⟩; exact Bool.false_ne_true h1)),
            add_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨⟨h1, _⟩, _⟩; exact Bool.false_ne_true h1)),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h1, _⟩; exact Bool.false_ne_true h1.symm)),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, _, h1, _⟩; exact Bool.false_ne_true h1)),
            add_zero]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨rfl, hM⟩, hP⟩),
            ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨_, h1, _⟩; exact Bool.false_ne_true h1.symm)),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hP, rfl, rfl, hM⟩),
            zero_add]
    · simp only [hP, hM, and_false, false_and, ↓reduceIte, add_zero]
  · simp only [hP, false_and, and_false, ↓reduceIte, add_zero]

end

/-! ## Section 2: `KUnwindowed` / `KBad1D` Soundness & 1D Inclusion-Exclusion -/

def computeKUnwindowedDown (X_lo Y_lo : Nat) : Mat2N :=
  let w0 := rowWt0Down X_lo Y_lo
  let wMid := rowWtMidDown X_lo Y_lo
  let w27 := rowWt27Down X_lo Y_lo
  let MA := buildMat2N false (fun _ => true) wMid
  let MB := buildMat2N true  (fun _ => true) wMid
  let M26 := mat2MulDown (mat2PowDown MA 13) (mat2PowDown MB 13)
  let entry (a b : Bool) : Nat :=
    let M0 := buildMat2N false (fun i => rowOutColor i == a) w0
    let M27 := buildMat2N true (fun i => rowEmbColor i == b) w27
    let Mf := mat2MulDown (mat2MulDown M0 M26) M27
    Mf.m00 + Mf.m11
  ⟨entry false false, entry false true, entry true false, entry true true⟩

def computeKUnwindowedUp (X_hi Y_hi : Nat) : Mat2N :=
  let w0 := rowWt0Up X_hi Y_hi
  let wMid := rowWtMidUp X_hi Y_hi
  let w27 := rowWt27Up X_hi Y_hi
  let MA := buildMat2N false (fun _ => true) wMid
  let MB := buildMat2N true  (fun _ => true) wMid
  let M26 := mat2MulUp (mat2PowUp MA 13) (mat2PowUp MB 13)
  let entry (a b : Bool) : Nat :=
    let M0 := buildMat2N false (fun i => rowOutColor i == a) w0
    let M27 := buildMat2N true (fun i => rowEmbColor i == b) w27
    let Mf := mat2MulUp (mat2MulUp M0 M26) M27
    Mf.m00 + Mf.m11
  ⟨entry false false, entry false true, entry true false, entry true true⟩

def computeKBad1DUp (X_hi Y_hi : Nat) (sc0 scA scB : Fin 27 → Int) (badPred : Int → Bool) : Mat2N :=
  let w0 := rowWt0Up X_hi Y_hi
  let wMid := rowWtMidUp X_hi Y_hi
  let w27 := rowWt27Up X_hi Y_hi
  let trA := buildTrans false (fun i => i != blockingIdx) scA wMid
  let trB := buildTrans true  (fun i => i != blockingIdx) scB wMid
  let P26 := PolyMat.iterRightUp trB 13 (PolyMat.iterRightUp trA 13 PolyMat.one)
  let Q0 := P26.stepLeftUp (buildTrans false (fun i => i != blockingIdx && rowOutColor i == false) sc0 w0)
  let Q1 := P26.stepLeftUp (buildTrans false (fun i => i != blockingIdx && rowOutColor i == true) sc0 w0)
  let tr27_0 := buildTrans true (fun i => i != blockingIdx && rowEmbColor i == false) scB w27
  let tr27_1 := buildTrans true (fun i => i != blockingIdx && rowEmbColor i == true) scB w27
  ⟨(Q0.stepRightUp tr27_0).sumBadTrace badPred,
   (Q0.stepRightUp tr27_1).sumBadTrace badPred,
   (Q1.stepRightUp tr27_0).sumBadTrace badPred,
   (Q1.stepRightUp tr27_1).sumBadTrace badPred⟩

private lemma mat2Mk_entry (f : Bool → Bool → Nat) (a b : Bool) :
    (Mat2N.mk (f false false) (f false true) (f true false) (f true true)).entry a b = f a b := by
  cases a <;> cases b <;> rfl

private lemma mat2_toR_ff (M : Mat2N) : M.toR false false = fpReal M.m00 := rfl
private lemma mat2_toR_tt (M : Mat2N) : M.toR true true = fpReal M.m11 := rfl

private lemma mk_poly_entry (P : PolyMat) (t0 t27 : Bool → List (Int × Mat2N))
    (badPred : Int → Bool) (a b : Bool) :
    (Mat2N.mk
      ((P.stepLeftUp (t0 false)).stepRightUp (t27 false) |>.sumBadTrace badPred)
      ((P.stepLeftUp (t0 false)).stepRightUp (t27 true)  |>.sumBadTrace badPred)
      ((P.stepLeftUp (t0 true)).stepRightUp  (t27 false) |>.sumBadTrace badPred)
      ((P.stepLeftUp (t0 true)).stepRightUp  (t27 true)  |>.sumBadTrace badPred)).entry a b =
    ((P.stepLeftUp (t0 a)).stepRightUp (t27 b)).sumBadTrace badPred := by
  cases a <;> cases b <;> rfl

private lemma computeKBad1DUp_entry (X_hi Y_hi : Nat) (sc0 scA scB : Fin 27 → Int)
    (badPred : Int → Bool) (a b : Bool) :
    (computeKBad1DUp X_hi Y_hi sc0 scA scB badPred).entry a b =
      (((PolyMat.iterRightUp (buildTrans true (fun i => i != blockingIdx) scB (rowWtMidUp X_hi Y_hi)) 13
          (PolyMat.iterRightUp (buildTrans false (fun i => i != blockingIdx) scA (rowWtMidUp X_hi Y_hi)) 13
            PolyMat.one)).stepLeftUp
        (buildTrans false (fun i => i != blockingIdx && rowOutColor i == a) sc0 (rowWt0Up X_hi Y_hi))).stepRightUp
        (buildTrans true (fun i => i != blockingIdx && rowEmbColor i == b) scB (rowWt27Up X_hi Y_hi))).sumBadTrace badPred := by
  unfold computeKBad1DUp
  exact mk_poly_entry _
    (fun a' => buildTrans false (fun i => i != blockingIdx && rowOutColor i == a') sc0 (rowWt0Up X_hi Y_hi))
    (fun b' => buildTrans true (fun i => i != blockingIdx && rowEmbColor i == b') scB (rowWt27Up X_hi Y_hi))
    badPred a b

private lemma matChainR_28_factor (M : Fin 28 → Mat2R) (M0 MA MB M27 : Mat2R)
    (h0 : M ⟨0, by omega⟩ = M0)
    (hA : ∀ t : Fin 28, 1 ≤ t.1 → t.1 < 14 → M t = MA)
    (hB : ∀ t : Fin 28, 14 ≤ t.1 → t.1 < 27 → M t = MB)
    (h27 : M ⟨27, by omega⟩ = M27) :
    matChainR M 28 (le_refl 28) =
      matMul (matMul M0 (matMul (matPow MA 13) (matPow MB 13))) M27 := by
  have h1 : matChainR M 1 (by omega) = M0 := by
    unfold matChainR; rw [h0]; funext a c; simp [matChainR, matMul, matId]
  have hpowA : ∀ k (hk : 1 + k ≤ 14),
      matChainR M (1 + k) (by omega) = matMul M0 (matPow MA k) := by
    intro k; induction k with
    | zero => intro _; rw [h1]; funext a c; simp [matPow, matMul, matId]
    | succ k ih =>
      intro hk
      change matMul (matChainR M (1 + k) (by omega)) (M ⟨1 + k, by omega⟩) = _
      rw [ih (by omega), hA ⟨1 + k, by omega⟩ (by dsimp; omega) (by dsimp; omega), matMul_assoc,
        ← matPow_succ_right]
  have h14 := hpowA 13 (le_refl 14)
  have hpowB : ∀ k (hk : 14 + k ≤ 27),
      matChainR M (14 + k) (by omega) = matMul (matMul M0 (matPow MA 13)) (matPow MB k) := by
    intro k; induction k with
    | zero => intro _; rw [h14]; funext a c; simp [matPow, matMul, matId]
    | succ k ih =>
      intro hk
      change matMul (matChainR M (14 + k) (by omega)) (M ⟨14 + k, by omega⟩) = _
      rw [ih (by omega), hB ⟨14 + k, by omega⟩ (by dsimp; omega) (by dsimp; omega), matMul_assoc,
        ← matPow_succ_right]
  have h27' := hpowB 13 (le_refl 27)
  change matMul (matChainR M 27 (by omega)) (M ⟨27, by omega⟩) = _
  rw [h27', h27, matMul_assoc M0]

lemma mat2PowDown_le {M : Mat2N} {MR : Mat2R} (hMR : ∀ a b, 0 ≤ MR a b)
    (hM : ∀ a b, M.toR a b ≤ MR a b) :
    ∀ k a b, (mat2PowDown M k).toR a b ≤ matPow MR k a b
  | 0, a, b => by simp [mat2PowDown, matPow, mat2Id_toR]
  | k + 1, a, b => by
    rw [matPow_succ_right]
    exact le_trans (mat2MulDown_le _ _ a b)
      (matMul_mono (fun _ _ => fpReal_nonneg _) hMR (mat2PowDown_le hMR hM k) hM a b)

lemma le_mat2PowUp {M : Mat2N} {MR : Mat2R} (hMR : ∀ a b, 0 ≤ MR a b)
    (hM : ∀ a b, MR a b ≤ M.toR a b) :
    ∀ k a b, matPow MR k a b ≤ (mat2PowUp M k).toR a b
  | 0, a, b => by simp [mat2PowUp, matPow, mat2Id_toR]
  | k + 1, a, b => by
    rw [matPow_succ_right]
    exact le_trans (matMul_mono (fun _ _ => matPow_nonneg hMR k _ _) (fun _ _ => fpReal_nonneg _)
      (le_mat2PowUp hMR hM k) hM a b) (le_mat2MulUp _ _ a b)

open scoped Classical in
/-- Exact walk-sum form of `K_exact X Y a b / cScale^1000`. -/
lemma K_exact_div_c1000_eq_sum (X Y : ℝ) (a b : Bool) :
    K_exact X Y a b / cScale ^ 1000 =
      ∑ w : Fin 28 → Fin 27,
        if isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0 := by
  unfold K_exact walksOutEmb
  rw [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  rw [Finset.sum_filter]
  have h1 : (∑ w : AdmittedWalk,
      if walkOutColor w = a ∧ walkEmbColor w = b then walkWeight X Y w / cScale ^ 1000 else 0) =
      ∑ w : AdmittedWalk,
        if rowOutColor (w.1 ⟨0, by omega⟩) = a ∧ rowEmbColor (w.1 ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w.1 t) else 0 :=
    Finset.sum_congr rfl fun w _ => by rw [walkWeight_div_c1000]; rfl
  rw [h1]
  have h2 := Fintype.sum_subtype_add_sum_subtype isAdmittedWalk (fun w =>
    if isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
    then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0)
  have h2a : (@Finset.univ {w : Fin 28 → Fin 27 // isAdmittedWalk w} (Subtype.fintype isAdmittedWalk)).sum
      (fun w => if isAdmittedWalk w.1 ∧ rowOutColor (w.1 ⟨0, by omega⟩) = a ∧ rowEmbColor (w.1 ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w.1 t) else 0) =
      ∑ w : AdmittedWalk,
        if rowOutColor (w.1 ⟨0, by omega⟩) = a ∧ rowEmbColor (w.1 ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w.1 t) else 0 := by
    have hinst : (Subtype.fintype isAdmittedWalk : Fintype AdmittedWalk) = instFintypeAdmittedWalk :=
      Subsingleton.elim _ _
    rw [hinst]
    exact Finset.sum_congr rfl fun w _ => by simp only [w.2, true_and]
  have h2b : (∑ w : {w : Fin 28 → Fin 27 // ¬isAdmittedWalk w},
      if isAdmittedWalk w.1 ∧ rowOutColor (w.1 ⟨0, by omega⟩) = a ∧ rowEmbColor (w.1 ⟨27, by omega⟩) = b
      then ∏ t : Fin 28, stepRealWt X Y t (w.1 t) else 0) = 0 :=
    Finset.sum_eq_zero fun w _ => by simp only [w.2, false_and, ↓reduceIte]
  rw [h2a, h2b, add_zero] at h2
  exact h2

private noncomputable def realStepMat (X Y : ℝ) (isB : Bool) (pred : Fin 27 → Prop)
    [DecidablePred pred] (t : Fin 28) : Mat2R := fun p q =>
  ∑ i : Fin 27, if pred i ∧ rowSrcBool isB i = p ∧ rowTgtBool isB i = q
    then stepRealWt X Y t i else 0

private lemma realStepMat_nonneg {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (isB : Bool) (pred : Fin 27 → Prop) [DecidablePred pred] (t : Fin 28) (p q : Bool) :
    0 ≤ realStepMat X Y isB pred t p q :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact stepRealWt_nonneg hX hY _ _; exact le_refl 0]

private lemma realStepMat_le_build {X Y : ℝ} (isB : Bool) (pred : Fin 27 → Prop) [DecidablePred pred]
    (predB : Fin 27 → Bool) (hpred : ∀ i, pred i ↔ predB i = true)
    (t : Fin 28) (wt : Fin 27 → Nat) (hwt : ∀ i, stepRealWt X Y t i ≤ fpReal (wt i)) (p q : Bool) :
    realStepMat X Y isB pred t p q ≤ (buildMat2N isB predB wt).toR p q := by
  rw [buildMat2N_toR]; refine Finset.sum_le_sum fun i _ => ?_
  simp only [← hpred i]; split_ifs
  · exact hwt i
  · exact le_refl 0

private lemma build_le_realStepMat {X Y : ℝ} (isB : Bool) (pred : Fin 27 → Prop) [DecidablePred pred]
    (predB : Fin 27 → Bool) (hpred : ∀ i, pred i ↔ predB i = true)
    (t : Fin 28) (wt : Fin 27 → Nat) (hwt : ∀ i, fpReal (wt i) ≤ stepRealWt X Y t i) (p q : Bool) :
    (buildMat2N isB predB wt).toR p q ≤ realStepMat X Y isB pred t p q := by
  rw [buildMat2N_toR]; refine Finset.sum_le_sum fun i _ => ?_
  simp only [← hpred i]; split_ifs
  · exact hwt i
  · exact le_refl 0

open scoped Classical in
private lemma closedWalks_fixedEnds_eq_matMul (X Y : ℝ) (a b : Bool) :
    (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
      then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) =
    let M0R := realStepMat X Y false (fun i => rowOutColor i = a) ⟨0, by omega⟩
    let MAR := realStepMat X Y false (fun _ => True) ⟨1, by omega⟩
    let MBR := realStepMat X Y true (fun _ => True) ⟨14, by omega⟩
    let M27R := realStepMat X Y true (fun i => rowEmbColor i = b) ⟨27, by omega⟩
    matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R false false +
    matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R true true := by
  classical
  let P (t : Fin 28) (i : Fin 27) : Prop :=
    (t.1 = 0 → rowOutColor i = a) ∧ (t.1 = 27 → rowEmbColor i = b)
  have hP_eq :
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) =
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ ∀ t : Fin 28, P t (w t)
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : (isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b) ↔
        (isClosedWalk w ∧ ∀ t : Fin 28, P t (w t)) := by
      constructor
      · rintro ⟨hc, ha, hb⟩; refine ⟨hc, fun t => ⟨fun ht0 => ?_, fun ht27 => ?_⟩⟩
        · have ht_eq : t = ⟨0, by decide⟩ := Fin.ext ht0; subst ht_eq; exact ha
        · have ht_eq : t = ⟨27, by decide⟩ := Fin.ext ht27; subst ht_eq; exact hb
      · rintro ⟨hc, hP⟩; exact ⟨hc, (hP ⟨0, by omega⟩).1 rfl, (hP ⟨27, by omega⟩).2 rfl⟩
    simp only [hiff]
  rw [hP_eq, sum_closedWalks_eq_trace P (stepRealWt X Y)]
  let M (t : Fin 28) : Mat2R := fun p q =>
    ∑ i : Fin 27, if P t i ∧ rowSrcBool (isLayoutB t) i = p ∧ rowTgtBool (isLayoutB t) i = q
      then stepRealWt X Y t i else 0
  let M0R := realStepMat X Y false (fun i => rowOutColor i = a) ⟨0, by omega⟩
  let MAR := realStepMat X Y false (fun _ => True) ⟨1, by omega⟩
  let MBR := realStepMat X Y true (fun _ => True) ⟨14, by omega⟩
  let M27R := realStepMat X Y true (fun i => rowEmbColor i = b) ⟨27, by omega⟩
  have hM0 : M ⟨0, by omega⟩ = M0R := by
    funext p q; refine Finset.sum_congr rfl fun i _ => ?_; simp [P, isLayoutB]
  have hMA : ∀ t : Fin 28, 1 ≤ t.1 → t.1 < 14 → M t = MAR := by
    intro t ht1 ht14; funext p q; refine Finset.sum_congr rfl fun i _ => ?_
    have hst : stepRealWt X Y t i = stepRealWt X Y ⟨1, by omega⟩ i := by
      unfold stepRealWt; simp [show t.1 ≠ 0 by omega, show t.1 ≠ 27 by omega]
    have hPt : P t i ↔ True := by
      simp only [P, show t.1 ≠ 0 by omega, show t.1 ≠ 27 by omega, false_implies, and_self]
    have hLB : isLayoutB t = false := by unfold isLayoutB; simp [show ¬(14 ≤ t.1) by omega]
    simp [hPt, hLB, hst]
  have hMB : ∀ t : Fin 28, 14 ≤ t.1 → t.1 < 27 → M t = MBR := by
    intro t ht14 ht27; funext p q; refine Finset.sum_congr rfl fun i _ => ?_
    have hst : stepRealWt X Y t i = stepRealWt X Y ⟨14, by omega⟩ i := by
      unfold stepRealWt; simp [show t.1 ≠ 0 by omega, show t.1 ≠ 27 by omega]
    have hPt : P t i ↔ True := by
      simp only [P, show t.1 ≠ 0 by omega, show t.1 ≠ 27 by omega, false_implies, and_self]
    have hLB : isLayoutB t = true := by unfold isLayoutB; simp [ht14]
    simp [hPt, hLB, hst]
  have hM27 : M ⟨27, by omega⟩ = M27R := by
    funext p q; refine Finset.sum_congr rfl fun i _ => ?_; simp [P, isLayoutB]
  rw [matChainR_28_factor M M0R MAR MBR M27R hM0 hMA hMB hM27]

private lemma chain28_le_up {M0R MAR MBR M27R : Mat2R} {M0N MAN MBN M27N : Mat2N}
    (hM0nn : ∀ p q, 0 ≤ M0R p q) (hMAnn : ∀ p q, 0 ≤ MAR p q) (hMBnn : ∀ p q, 0 ≤ MBR p q)
    (hle0 : ∀ p q, M0R p q ≤ M0N.toR p q) (hleA : ∀ p q, MAR p q ≤ MAN.toR p q)
    (hleB : ∀ p q, MBR p q ≤ MBN.toR p q) (hle27 : ∀ p q, M27R p q ≤ M27N.toR p q) :
    matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R false false +
      matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R true true ≤
    (mat2MulUp (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))) M27N).toR false false +
      (mat2MulUp (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))) M27N).toR true true := by
  have h26 : ∀ p q, matMul (matPow MAR 13) (matPow MBR 13) p q ≤
      (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13)).toR p q := fun p q =>
    le_trans (matMul_mono (fun _ _ => matPow_nonneg hMAnn 13 _ _) (fun _ _ => fpReal_nonneg _)
      (le_mat2PowUp hMAnn hleA 13) (le_mat2PowUp hMBnn hleB 13) p q) (le_mat2MulUp _ _ p q)
  have h026 : ∀ p q, matMul M0R (matMul (matPow MAR 13) (matPow MBR 13)) p q ≤
      (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))).toR p q := fun p q =>
    le_trans (matMul_mono hM0nn (fun _ _ => fpReal_nonneg _) hle0 h26 p q) (le_mat2MulUp _ _ p q)
  have hfull : ∀ p q, matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R p q ≤
      (mat2MulUp (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))) M27N).toR p q := fun p q =>
    le_trans (matMul_mono (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hM0nn _ _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (matPow_nonneg hMAnn 13 _ _) (matPow_nonneg hMBnn 13 _ _)))
      (fun _ _ => fpReal_nonneg _) h026 hle27 p q) (le_mat2MulUp _ _ p q)
  exact add_le_add (hfull false false) (hfull true true)

private lemma down_le_chain28 {M0R MAR MBR M27R : Mat2R} {M0N MAN MBN M27N : Mat2N}
    (hMAnn : ∀ p q, 0 ≤ MAR p q) (hMBnn : ∀ p q, 0 ≤ MBR p q) (hM27nn : ∀ p q, 0 ≤ M27R p q)
    (hle0 : ∀ p q, M0N.toR p q ≤ M0R p q) (hleA : ∀ p q, MAN.toR p q ≤ MAR p q)
    (hleB : ∀ p q, MBN.toR p q ≤ MBR p q) (hle27 : ∀ p q, M27N.toR p q ≤ M27R p q) :
    (mat2MulDown (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))) M27N).toR false false +
      (mat2MulDown (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))) M27N).toR true true ≤
    matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R false false +
      matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R true true := by
  have h26nn : ∀ p q, 0 ≤ matMul (matPow MAR 13) (matPow MBR 13) p q := fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (matPow_nonneg hMAnn 13 _ _) (matPow_nonneg hMBnn 13 _ _)
  have h26 : ∀ p q, (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13)).toR p q ≤
      matMul (matPow MAR 13) (matPow MBR 13) p q := fun p q =>
    le_trans (mat2MulDown_le _ _ p q)
      (matMul_mono (fun _ _ => fpReal_nonneg _) (fun _ _ => matPow_nonneg hMBnn 13 _ _)
        (mat2PowDown_le hMAnn hleA 13) (mat2PowDown_le hMBnn hleB 13) p q)
  have h026 : ∀ p q, (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))).toR p q ≤
      matMul M0R (matMul (matPow MAR 13) (matPow MBR 13)) p q := fun p q =>
    le_trans (mat2MulDown_le _ _ p q) (matMul_mono (fun _ _ => fpReal_nonneg _) h26nn hle0 h26 p q)
  have hfull : ∀ p q,
      (mat2MulDown (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))) M27N).toR p q ≤
      matMul (matMul M0R (matMul (matPow MAR 13) (matPow MBR 13))) M27R p q := fun p q =>
    le_trans (mat2MulDown_le _ _ p q) (matMul_mono (fun _ _ => fpReal_nonneg _) hM27nn h026 hle27 p q)
  exact add_le_add (hfull false false) (hfull true true)

open scoped Classical in
/-- Exact real closed-walk upper bound via `computeKUnwindowedUp`. -/
theorem K_exact_div_le_unwindowedUp {X Y : ℝ} {X_hi Y_hi : Nat}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXh : X ≤ fpReal X_hi) (hYh : Y ≤ fpReal Y_hi) (a b : Bool) :
    K_exact X Y a b / cScale ^ 1000 ≤ fpReal ((computeKUnwindowedUp X_hi Y_hi).entry a b) := by
  rw [K_exact_div_c1000_eq_sum]
  have hsub :
      (∑ w : Fin 28 → Fin 27,
        if isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) ≤
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) := by
    refine Finset.sum_le_sum fun w _ => ?_
    have hnn : 0 ≤ ∏ t : Fin 28, stepRealWt X Y t (w t) :=
      Finset.prod_nonneg fun t _ => stepRealWt_nonneg hX hY t (w t)
    by_cases h1 : isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1.1, h1.2⟩)]
    · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
  refine le_trans hsub ?_
  rw [closedWalks_fixedEnds_eq_matMul]
  dsimp only
  let M0N := buildMat2N false (fun i => rowOutColor i == a) (rowWt0Up X_hi Y_hi)
  let MAN := buildMat2N false (fun _ => true) (rowWtMidUp X_hi Y_hi)
  let MBN := buildMat2N true  (fun _ => true) (rowWtMidUp X_hi Y_hi)
  let M27N := buildMat2N true (fun i => rowEmbColor i == b) (rowWt27Up X_hi Y_hi)
  have hEq : (computeKUnwindowedUp X_hi Y_hi).entry a b =
      (mat2MulUp (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))) M27N).m00 +
      (mat2MulUp (mat2MulUp M0N (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13))) M27N).m11 := by
    unfold computeKUnwindowedUp
    exact mat2Mk_entry (fun a' b' =>
      let Mf := mat2MulUp (mat2MulUp (buildMat2N false (fun i => rowOutColor i == a') (rowWt0Up X_hi Y_hi))
        (mat2MulUp (mat2PowUp MAN 13) (mat2PowUp MBN 13)))
        (buildMat2N true (fun i => rowEmbColor i == b') (rowWt27Up X_hi Y_hi))
      Mf.m00 + Mf.m11) a b
  rw [hEq, fpReal_add, ← mat2_toR_ff, ← mat2_toR_tt]
  exact chain28_le_up
    (realStepMat_nonneg hX hY false (fun i => rowOutColor i = a) ⟨0, by omega⟩)
    (realStepMat_nonneg hX hY false (fun _ => True) ⟨1, by omega⟩)
    (realStepMat_nonneg hX hY true (fun _ => True) ⟨14, by omega⟩)
    (realStepMat_le_build false _ (fun i => rowOutColor i == a) (fun _ => beq_iff_eq.symm)
      ⟨0, by omega⟩ (rowWt0Up X_hi Y_hi) (le_rowWt0Up hX hY hXh hYh))
    (realStepMat_le_build false _ (fun _ => true) (fun _ => by simp)
      ⟨1, by omega⟩ (rowWtMidUp X_hi Y_hi) (le_rowWtMidUp hX hY hXh hYh ⟨1, by omega⟩ (by simp) (by simp)))
    (realStepMat_le_build true _ (fun _ => true) (fun _ => by simp)
      ⟨14, by omega⟩ (rowWtMidUp X_hi Y_hi) (le_rowWtMidUp hX hY hXh hYh ⟨14, by omega⟩ (by simp) (by simp)))
    (realStepMat_le_build true _ (fun i => rowEmbColor i == b) (fun _ => beq_iff_eq.symm)
      ⟨27, by omega⟩ (rowWt27Up X_hi Y_hi) (le_rowWt27Up hX hY hXh hYh))

open scoped Classical in
/-- Exact real closed-walk lower bound via `computeKUnwindowedDown`. -/
theorem unwindowedDown_le_closedWalks {X Y : ℝ} {X_lo Y_lo : Nat}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXl : fpReal X_lo ≤ X) (hYl : fpReal Y_lo ≤ Y) (a b : Bool) :
    fpReal ((computeKUnwindowedDown X_lo Y_lo).entry a b) ≤
      ∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0 := by
  rw [closedWalks_fixedEnds_eq_matMul]
  dsimp only
  let M0N := buildMat2N false (fun i => rowOutColor i == a) (rowWt0Down X_lo Y_lo)
  let MAN := buildMat2N false (fun _ => true) (rowWtMidDown X_lo Y_lo)
  let MBN := buildMat2N true  (fun _ => true) (rowWtMidDown X_lo Y_lo)
  let M27N := buildMat2N true (fun i => rowEmbColor i == b) (rowWt27Down X_lo Y_lo)
  have hEq : (computeKUnwindowedDown X_lo Y_lo).entry a b =
      (mat2MulDown (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))) M27N).m00 +
      (mat2MulDown (mat2MulDown M0N (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13))) M27N).m11 := by
    unfold computeKUnwindowedDown
    exact mat2Mk_entry (fun a' b' =>
      let Mf := mat2MulDown (mat2MulDown (buildMat2N false (fun i => rowOutColor i == a') (rowWt0Down X_lo Y_lo))
        (mat2MulDown (mat2PowDown MAN 13) (mat2PowDown MBN 13)))
        (buildMat2N true (fun i => rowEmbColor i == b') (rowWt27Down X_lo Y_lo))
      Mf.m00 + Mf.m11) a b
  rw [hEq, fpReal_add, ← mat2_toR_ff, ← mat2_toR_tt]
  exact down_le_chain28
    (realStepMat_nonneg hX hY false (fun _ => True) ⟨1, by omega⟩)
    (realStepMat_nonneg hX hY true (fun _ => True) ⟨14, by omega⟩)
    (realStepMat_nonneg hX hY true (fun i => rowEmbColor i = b) ⟨27, by omega⟩)
    (build_le_realStepMat false _ (fun i => rowOutColor i == a) (fun _ => beq_iff_eq.symm)
      ⟨0, by omega⟩ (rowWt0Down X_lo Y_lo) (rowWt0Down_le hX hY hXl hYl))
    (build_le_realStepMat false _ (fun _ => true) (fun _ => by simp)
      ⟨1, by omega⟩ (rowWtMidDown X_lo Y_lo) (rowWtMidDown_le hX hY hXl hYl ⟨1, by omega⟩ (by simp) (by simp)))
    (build_le_realStepMat true _ (fun _ => true) (fun _ => by simp)
      ⟨14, by omega⟩ (rowWtMidDown X_lo Y_lo) (rowWtMidDown_le hX hY hXl hYl ⟨14, by omega⟩ (by simp) (by simp)))
    (build_le_realStepMat true _ (fun i => rowEmbColor i == b) (fun _ => beq_iff_eq.symm)
      ⟨27, by omega⟩ (rowWt27Down X_lo Y_lo) (rowWt27Down_le hX hY hXl hYl))

/-- Shifted score functions for `S_1 - L(w_0)` and `S_2 - U(w_0)`. -/
def sc0_S1 (i : Fin 27) : Int := s1Step false (rowVal i) - lHeadA (rowVal i)
def scA_S1 (i : Fin 27) : Int := s1Step false (rowVal i)
def scB_S1 (i : Fin 27) : Int := s1Step true  (rowVal i)
def sc0_S2 (i : Fin 27) : Int := s2Step false (rowVal i) - uHeadA (rowVal i)
def scA_S2 (i : Fin 27) : Int := s2Step false (rowVal i)
def scB_S2 (i : Fin 27) : Int := s2Step true  (rowVal i)

private lemma score_filter_eq_walkSum (stepFn : Bool → Nat → Int) (headFn : Nat → Int)
    (w : Fin 28 → Fin 27) :
    (stepFn false (rowVal (w ⟨0, by omega⟩)) - headFn (rowVal (w ⟨0, by omega⟩))) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
        (if isLayoutB t then stepFn true (rowVal (w t)) else stepFn false (rowVal (w t))) =
    (∑ t : Fin 28, stepFn (isLayoutB t) (rowVal (w t))) - headFn (rowVal (w ⟨0, by omega⟩)) := by
  rw [← Finset.add_sum_erase Finset.univ (fun t : Fin 28 => stepFn (isLayoutB t) (rowVal (w t)))
    (Finset.mem_univ ⟨0, by omega⟩)]
  have hfilt : Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1) =
      Finset.univ.erase ⟨0, by omega⟩ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff]; omega
  rw [hfilt]
  have hsum : ∑ t ∈ Finset.univ.erase ⟨0, by omega⟩,
      (if isLayoutB t then stepFn true (rowVal (w t)) else stepFn false (rowVal (w t))) =
      ∑ t ∈ Finset.univ.erase ⟨0, by omega⟩, stepFn (isLayoutB t) (rowVal (w t)) :=
    Finset.sum_congr rfl fun t _ => by cases isLayoutB t <;> rfl
  rw [hsum]; simp [isLayoutB]

/-- **1D Inclusion-Exclusion Lower Bound on `K_exact X Y / cScale^1000`**:
`K_all_down - K_b1_up - K_b2_up ≤ K_exact X Y / cScale^1000`! -/
theorem K0_1d_incl_excl_le_K_exact {X Y : ℝ} {X_lo X_hi Y_lo Y_hi : Nat}
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXl : fpReal X_lo ≤ X) (hXh : X ≤ fpReal X_hi)
    (hYl : fpReal Y_lo ≤ Y) (hYh : Y ≤ fpReal Y_hi) (a b : Bool) :
    let K_all := computeKUnwindowedDown X_lo Y_lo
    let K_b1 := computeKBad1DUp X_hi Y_hi sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0))
    let K_b2 := computeKBad1DUp X_hi Y_hi sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s))
    fpReal (K_all.entry a b) - fpReal (K_b1.entry a b) - fpReal (K_b2.entry a b) ≤
      K_exact X Y a b / cScale ^ 1000 := by
  classical
  intro K_all K_b1 K_b2
  have hAll := unwindowedDown_le_closedWalks hX hY hXl hYl a b
  have hB1 : (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
         rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
         decide (sc0_S1 (w ⟨0, by omega⟩) +
           ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
             (if isLayoutB t then scB_S1 (w t) else scA_S1 (w t)) < 0) = true
      then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) ≤ fpReal (K_b1.entry a b) := by
    change _ ≤ fpReal ((computeKBad1DUp X_hi Y_hi sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0))).entry a b)
    rw [computeKBad1DUp_entry]
    exact sum_liveBad_le_polyMat (stepRealWt X Y) (stepRealWt_nonneg hX hY)
      (rowWt0Up X_hi Y_hi) (rowWtMidUp X_hi Y_hi) (rowWt27Up X_hi Y_hi)
      (le_rowWt0Up hX hY hXh hYh) (le_rowWtMidUp hX hY hXh hYh) (le_rowWt27Up hX hY hXh hYh)
      sc0_S1 scA_S1 scB_S1 a b (fun s => decide (s < 0))
  have hB2 : (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
         rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
         decide (0 < sc0_S2 (w ⟨0, by omega⟩) +
           ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
             (if isLayoutB t then scB_S2 (w t) else scA_S2 (w t))) = true
      then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) ≤ fpReal (K_b2.entry a b) := by
    change _ ≤ fpReal ((computeKBad1DUp X_hi Y_hi sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s))).entry a b)
    rw [computeKBad1DUp_entry]
    exact sum_liveBad_le_polyMat (stepRealWt X Y) (stepRealWt_nonneg hX hY)
      (rowWt0Up X_hi Y_hi) (rowWtMidUp X_hi Y_hi) (rowWt27Up X_hi Y_hi)
      (le_rowWt0Up hX hY hXh hYh) (le_rowWtMidUp hX hY hXh hYh) (le_rowWt27Up hX hY hXh hYh)
      sc0_S2 scA_S2 scB_S2 a b (fun s => decide (0 < s))
  rw [K_exact_div_c1000_eq_sum]
  have hpt :
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) -
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
           rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
           decide (sc0_S1 (w ⟨0, by omega⟩) +
             ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
               (if isLayoutB t then scB_S1 (w t) else scA_S1 (w t)) < 0) = true
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) -
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
           rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
           decide (0 < sc0_S2 (w ⟨0, by omega⟩) +
             ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
               (if isLayoutB t then scB_S2 (w t) else scA_S2 (w t))) = true
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0) ≤
      ∑ w : Fin 28 → Fin 27,
        if isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
        then ∏ t : Fin 28, stepRealWt X Y t (w t) else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [show sc0_S1 (w ⟨0, by omega⟩) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
          (if isLayoutB t then scB_S1 (w t) else scA_S1 (w t)) =
        walkSumS1 w - lHeadA (rowVal (w ⟨0, by omega⟩)) from
      score_filter_eq_walkSum s1Step lHeadA w]
    rw [show sc0_S2 (w ⟨0, by omega⟩) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
          (if isLayoutB t then scB_S2 (w t) else scA_S2 (w t)) =
        walkSumS2 w - uHeadA (rowVal (w ⟨0, by omega⟩)) from
      score_filter_eq_walkSum s2Step uHeadA w]
    have hnn : 0 ≤ ∏ t : Fin 28, stepRealWt X Y t (w t) :=
      Finset.prod_nonneg fun t _ => stepRealWt_nonneg hX hY t (w t)
    by_cases hcl : isClosedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcl)]
      rcases hcl with ⟨hc, ha, hb⟩
      by_cases hblk : ∃ t : Fin 28, w t = blockingIdx
      · have hadm : isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b :=
          ⟨⟨hc, Or.inl hblk⟩, ha, hb⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hadm)]
        split_ifs <;> linarith
      · have hlive : ∀ t : Fin 28, w t ≠ blockingIdx := fun t ht => hblk ⟨t, ht⟩
        by_cases hs1 : walkSumS1 w ≥ lHeadA (rowVal (w ⟨0, by omega⟩))
        · by_cases hs2 : walkSumS2 w ≤ uHeadA (rowVal (w ⟨0, by omega⟩))
          · have hadm : isAdmittedWalk w ∧ rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b :=
              ⟨⟨hc, Or.inr ⟨hs1, hs2⟩⟩, ha, hb⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hadm)]
            split_ifs <;> linarith
          · have h2c : isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
                rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
                decide (0 < walkSumS2 w - uHeadA (rowVal (w ⟨0, by omega⟩))) = true :=
              ⟨hc, hlive, ha, hb, decide_eq_true (by omega)⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h2c)]
            split_ifs <;> linarith
        · have h1c : isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
              rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
              decide (walkSumS1 w - lHeadA (rowVal (w ⟨0, by omega⟩)) < 0) = true :=
            ⟨hc, hlive, ha, hb, decide_eq_true (by omega)⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1c)]
          split_ifs <;> linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcl)]
      split_ifs <;> linarith
  linarith only [hAll, hB1, hB2, hpt]

end
end C4aCapSet
