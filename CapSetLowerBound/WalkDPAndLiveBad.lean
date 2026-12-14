module

public import CapSetLowerBound.WeightsAndStepMatrix

/-!
# 1D Shifted-Score Walk DP and Live Bad-Walk Upper Bound (`sum_liveBad_le_polyMat`)

Bounds all closed non-blocking walks violating the `S_1`/`S_2` head windows via the 26-step
shifted-score `PolyMat` automaton `P26 = iterRightUp trB 13 (iterRightUp trA 13 one)`, flanked by
`stepLeftUp tr0` (step `0`) and `stepRightUp tr27` (step `27`).
-/

@[expose] public section

namespace C4aCapSet

section
open Classical

private def eConsPerm (k : Nat) : (Fin (k + 1) → Fin 27) ≃ Fin 27 × (Fin k → Fin 27) where
  toFun w := (w ⟨0, by omega⟩, fun j => w ⟨j.1 + 1, by omega⟩)
  invFun p j := if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
  left_inv w := funext fun j => by
    dsimp only; split_ifs with hj
    · congr 1; exact Fin.ext (by dsimp; omega)
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (by simp) (funext fun j => by simp)

private def e28Split : (Fin 28 → Fin 27) ≃ Fin 27 × ((Fin 13 → Fin 27) × (Fin 13 → Fin 27)) × Fin 27 where
  toFun w := (w ⟨0, by omega⟩,
    ((fun j => w ⟨1 + j.1, by omega⟩), (fun j => w ⟨14 + j.1, by omega⟩)),
    w ⟨27, by omega⟩)
  invFun p t :=
    if h0t : t.1 = 0 then p.1
    else if h14 : t.1 < 14 then p.2.1.1 ⟨t.1 - 1, by omega⟩
    else if h27 : t.1 < 27 then p.2.1.2 ⟨t.1 - 14, by omega⟩
    else p.2.2
  left_inv w := funext fun t => by
    dsimp only; split_ifs with h0t h14 h27
    · congr 1; exact Fin.ext (by dsimp; omega)
    · congr 1; exact Fin.ext (by dsimp; omega)
    · congr 1; exact Fin.ext (by dsimp; omega)
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨i0, ⟨wA, wB⟩, i27⟩
    refine Prod.ext (by simp) (Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) (by simp))
    · simp [show 1 + j.1 < 14 by omega]
    · simp [show ¬(14 + j.1 < 14) by omega, show 14 + j.1 < 27 by omega]

private lemma iterRightUp_walk_bound
    (W : Fin 28 → Fin 27 → ℝ) (hW : ∀ t i, 0 ≤ W t i)
    (wtMid : Fin 27 → Nat)
    (hM : ∀ (t : Fin 28), t.1 ≠ 0 → t.1 ≠ 27 → ∀ i, W t i ≤ fpReal (wtMid i))
    (start k : Nat) (hsk : start + k ≤ 28)
    (Pinit : PolyMat) (isB_step : Bool) (scStep : Fin 27 → Int)
    (hLay : ∀ j : Fin k, isLayoutB ⟨start + j.1, by omega⟩ = isB_step)
    (hMid : ∀ j : Fin k, start + j.1 ≠ 0 ∧ start + j.1 ≠ 27)
    (s : Int) (p0 pk : Bool) :
    let tr := buildTrans isB_step (fun i => i != blockingIdx) scStep wtMid
    ∑ w : Fin k → Fin 27,
      (if (∀ j : Fin k, w j ≠ blockingIdx) ∧
          (if h0' : k = 0 then True
           else rowTgtBool isB_step (w ⟨k - 1, by omega⟩) = pk ∧
                ∀ (j : Fin k) (hj : j.1 + 1 < k),
                  rowTgtBool isB_step (w j) = rowSrcBool isB_step (w ⟨j.1 + 1, hj⟩))
       then
         (Pinit.atScore (s - ∑ j : Fin k, scStep (w j))).toR p0
           (if h0' : k = 0 then pk else rowSrcBool isB_step (w ⟨0, by omega⟩)) *
         ∏ j : Fin k, W ⟨start + j.1, by omega⟩ (w j)
       else 0) ≤
    ((PolyMat.iterRightUp tr k Pinit).atScore s).toR p0 pk := by
  induction k generalizing start Pinit with
  | zero =>
    intro tr
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 27)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact Fin.elim0 j
    rw [huniv, Finset.sum_singleton]
    simp [PolyMat.iterRightUp]
  | succ k ih =>
    intro tr
    have hLay' : ∀ j : Fin k, isLayoutB ⟨(start + 1) + j.1, by omega⟩ = isB_step := fun j => by
      simpa [show (start + 1) + j.1 = start + (j.1 + 1) by omega] using hLay ⟨j.1 + 1, by omega⟩
    have hMid' : ∀ j : Fin k, (start + 1) + j.1 ≠ 0 ∧ (start + 1) + j.1 ≠ 27 := fun j => by
      simpa [show (start + 1) + j.1 = start + (j.1 + 1) by omega] using hMid ⟨j.1 + 1, by omega⟩
    have hih := ih (start + 1) (by omega) (Pinit.stepRightUp tr) hLay' hMid'
    refine le_trans ?_ hih
    rw [← Equiv.sum_comp (eConsPerm k).symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_sum fun tl _ => ?_
    set s_tl := ∑ j : Fin k, scStep (tl j)
    set q_tl : Bool := if hk0 : k = 0 then pk else rowSrcBool isB_step (tl ⟨0, by omega⟩)
    have hstep_i0 :
        ∑ i0 : Fin 27,
          (if i0 ≠ blockingIdx ∧ rowTgtBool isB_step i0 = q_tl
           then (Pinit.atScore (s - s_tl - scStep i0)).toR p0 (rowSrcBool isB_step i0) *
                W ⟨start, by omega⟩ i0
           else 0) ≤
        ((Pinit.stepRightUp tr).atScore (s - s_tl)).toR p0 q_tl := by
      refine le_trans ?_ (Pinit.le_atScore_stepRightUp tr (s - s_tl) p0 q_tl)
      have hstep_wt : ∀ i0 : Fin 27, W ⟨start, by omega⟩ i0 ≤ fpReal (wtMid i0) := fun i0 =>
        hM ⟨start, by omega⟩ (hMid ⟨0, by omega⟩).1 (hMid ⟨0, by omega⟩).2 i0
      have heval : (tr.map fun p => matMul (Pinit.atScore (s - s_tl - p.1)).toR p.2.toR p0 q_tl).sum =
          ∑ i0 : Fin 27,
            if i0 ≠ blockingIdx ∧ rowTgtBool isB_step i0 = q_tl
            then (Pinit.atScore (s - s_tl - scStep i0)).toR p0 (rowSrcBool isB_step i0) *
                 fpReal (wtMid i0)
            else 0 := by
        change evalTrRight tr (fun d b => (Pinit.atScore (s - s_tl - d)).toR p0 b) q_tl = _
        rw [evalTrRight_buildTrans]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        simp [bne_iff_ne]
      rw [heval]
      refine Finset.sum_le_sum fun i0 _ => ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_left (hstep_wt i0) (fpReal_nonneg _)
      · exact le_refl 0
    have hprod_nn : 0 ≤ ∏ j : Fin k, W ⟨(start + 1) + j.1, by omega⟩ (tl j) :=
      Finset.prod_nonneg fun j _ => hW _ _
    by_cases htl : (∀ j : Fin k, tl j ≠ blockingIdx) ∧
        (if h0' : k = 0 then True
         else rowTgtBool isB_step (tl ⟨k - 1, by omega⟩) = pk ∧
              ∀ (j : Fin k) (hj : j.1 + 1 < k),
                rowTgtBool isB_step (tl j) = rowSrcBool isB_step (tl ⟨j.1 + 1, hj⟩))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htl)]
      have hlhs_eq :
          ∑ i0 : Fin 27,
            (if (∀ j : Fin (k + 1), (eConsPerm k).symm (i0, tl) j ≠ blockingIdx) ∧
                (if h0' : k + 1 = 0 then True
                 else rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) ⟨k + 1 - 1, by omega⟩) = pk ∧
                      ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
                        rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) j) =
                          rowSrcBool isB_step ((eConsPerm k).symm (i0, tl) ⟨j.1 + 1, hj⟩))
             then (Pinit.atScore (s - ∑ j : Fin (k + 1), scStep ((eConsPerm k).symm (i0, tl) j))).toR p0
                    (if h0' : k + 1 = 0 then pk else rowSrcBool isB_step ((eConsPerm k).symm (i0, tl) ⟨0, by omega⟩)) *
                  ∏ j : Fin (k + 1), W ⟨start + j.1, by omega⟩ ((eConsPerm k).symm (i0, tl) j)
             else 0) =
          (∑ i0 : Fin 27,
            if i0 ≠ blockingIdx ∧ rowTgtBool isB_step i0 = q_tl
            then (Pinit.atScore (s - s_tl - scStep i0)).toR p0 (rowSrcBool isB_step i0) *
                 W ⟨start, by omega⟩ i0
            else 0) * ∏ j : Fin k, W ⟨(start + 1) + j.1, by omega⟩ (tl j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        have hsum_sc : ∑ j : Fin (k + 1), scStep ((eConsPerm k).symm (i0, tl) j) = scStep i0 + s_tl := by
          rw [Fin.sum_univ_succ]; congr 1
        have hsub_sc : s - (scStep i0 + s_tl) = s - s_tl - scStep i0 := by omega
        have hprod_w : ∏ j : Fin (k + 1), W ⟨start + j.1, by omega⟩ ((eConsPerm k).symm (i0, tl) j) =
            W ⟨start, by omega⟩ i0 * ∏ j : Fin k, W ⟨(start + 1) + j.1, by omega⟩ (tl j) := by
          rw [Fin.prod_univ_succ]; congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          have hidx : (⟨start + (j.1 + 1), by omega⟩ : Fin 28) = ⟨(start + 1) + j.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          simp [eConsPerm, hidx]
        have hcond_i0 :
            ((∀ j : Fin (k + 1), (eConsPerm k).symm (i0, tl) j ≠ blockingIdx) ∧
              rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) ⟨k, by omega⟩) = pk ∧
              ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
                rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) j) =
                  rowSrcBool isB_step ((eConsPerm k).symm (i0, tl) ⟨j.1 + 1, hj⟩)) ↔
            (i0 ≠ blockingIdx ∧ rowTgtBool isB_step i0 = q_tl) := by
          constructor
          · rintro ⟨hblk, hlast, hadj⟩
            refine ⟨by simpa [eConsPerm] using hblk ⟨0, by omega⟩, ?_⟩
            by_cases hk0 : k = 0
            · subst hk0; simpa [q_tl, eConsPerm] using hlast
            · simpa [q_tl, hk0, eConsPerm] using hadj ⟨0, by omega⟩ (by dsimp; omega)
          · rintro ⟨hi0, hqt⟩
            refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
            · by_cases hj0 : j.1 = 0
              · simp only [eConsPerm, Equiv.coe_fn_symm_mk, hj0, ↓reduceDIte]; exact hi0
              · simp only [eConsPerm, Equiv.coe_fn_symm_mk, hj0, ↓reduceDIte]; exact htl.1 ⟨j.1 - 1, by omega⟩
            · by_cases hk0 : k = 0
              · subst hk0; simpa [q_tl, eConsPerm] using hqt
              · simp only [hk0, ↓reduceDIte] at htl
                simpa [eConsPerm, hk0] using htl.2.1
            · by_cases hj0 : j.1 = 0
              · have hk0 : k ≠ 0 := by omega
                simp only [q_tl, hk0, ↓reduceDIte] at hqt
                simp only [eConsPerm, Equiv.coe_fn_symm_mk, hj0, ↓reduceDIte]
                exact hqt
              · have hk0 : k ≠ 0 := by omega
                simp only [hk0, ↓reduceDIte] at htl
                have hstep := htl.2.2 ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
                have hsub1 : j.1 - 1 + 1 = j.1 := by omega
                have hsub2 : j.1 + 1 - 1 = j.1 := by omega
                simp only [eConsPerm, Equiv.coe_fn_symm_mk, hj0, ↓reduceDIte, show j.1 + 1 ≠ 0 by omega]
                simpa [hsub1, hsub2] using hstep
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          hcond_i0, hsum_sc, hsub_sc, hprod_w]
        split_ifs
        · simp only [eConsPerm, Equiv.coe_fn_symm_mk, ↓reduceDIte]; ring
        · simp
      rw [hlhs_eq]
      exact mul_le_mul_of_nonneg_right hstep_i0 hprod_nn
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htl)]
      have hzero : ∀ i0 : Fin 27,
          ¬((∀ j : Fin (k + 1), (eConsPerm k).symm (i0, tl) j ≠ blockingIdx) ∧
            (if h0' : k + 1 = 0 then True
             else rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) ⟨k + 1 - 1, by omega⟩) = pk ∧
                  ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
                    rowTgtBool isB_step ((eConsPerm k).symm (i0, tl) j) =
                      rowSrcBool isB_step ((eConsPerm k).symm (i0, tl) ⟨j.1 + 1, hj⟩))) := by
        intro i0 h; apply htl
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at h
        refine ⟨fun j => by simpa [eConsPerm] using h.1 ⟨j.1 + 1, by omega⟩, ?_⟩
        by_cases hk0 : k = 0
        · simp [hk0]
        · simp only [hk0, ↓reduceDIte]
          refine ⟨by simpa [eConsPerm, hk0] using h.2.1, fun j hj => ?_⟩
          have hstep := h.2.2 ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
          simp only [eConsPerm, Equiv.coe_fn_symm_mk, show j.1 + 1 ≠ 0 by omega,
            show j.1 + 1 + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hstep
          exact hstep
      exact le_of_eq (Finset.sum_eq_zero fun i0 _ => ite_eq_right_of_eq_false _ _ (eq_false (hzero i0)))

private def mid13Cond (scA scB : Fin 27 → Int) (p1 p27 : Bool) (s : Int)
    (wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27)) : Prop :=
  (∀ j : Fin 13, wM.1 j ≠ blockingIdx) ∧ (∀ j : Fin 13, wM.2 j ≠ blockingIdx) ∧
  rowSrcBool false (wM.1 ⟨0, by omega⟩) = p1 ∧
  rowTgtBool false (wM.1 ⟨12, by omega⟩) = rowSrcBool true (wM.2 ⟨0, by omega⟩) ∧
  rowTgtBool true (wM.2 ⟨12, by omega⟩) = p27 ∧
  (∀ (j : Fin 13) (hj : j.1 + 1 < 13), rowTgtBool false (wM.1 j) = rowSrcBool false (wM.1 ⟨j.1 + 1, hj⟩)) ∧
  (∀ (j : Fin 13) (hj : j.1 + 1 < 13), rowTgtBool true (wM.2 j) = rowSrcBool true (wM.2 ⟨j.1 + 1, hj⟩)) ∧
  (∑ j : Fin 13, scA (wM.1 j)) + (∑ j : Fin 13, scB (wM.2 j)) = s

private lemma polyMat_13_13_walk_bound
    (W : Fin 28 → Fin 27 → ℝ) (hW : ∀ t i, 0 ≤ W t i)
    (wtMid : Fin 27 → Nat)
    (hM : ∀ (t : Fin 28), t.1 ≠ 0 → t.1 ≠ 27 → ∀ i, W t i ≤ fpReal (wtMid i))
    (scA scB : Fin 27 → Int) (s : Int) (p1 p27 : Bool) :
    let trA := buildTrans false (fun i => i != blockingIdx) scA wtMid
    let trB := buildTrans true  (fun i => i != blockingIdx) scB wtMid
    let P26 := PolyMat.iterRightUp trB 13 (PolyMat.iterRightUp trA 13 PolyMat.one)
    ∑ wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27),
      (if mid13Cond scA scB p1 p27 s wM
       then (∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wM.1 j)) *
            (∏ j : Fin 13, W ⟨14 + j.1, by omega⟩ (wM.2 j)) else 0) ≤
    (P26.atScore s).toR p1 p27 := by
  intro trA trB P26
  let PA13 := PolyMat.iterRightUp trA 13 PolyMat.one
  have hPA13 : ∀ (s0 : Int) (q0 q1 : Bool),
      ∑ wA : Fin 13 → Fin 27,
        (if (∀ j : Fin 13, wA j ≠ blockingIdx) ∧
            rowSrcBool false (wA ⟨0, by omega⟩) = q0 ∧
            rowTgtBool false (wA ⟨12, by omega⟩) = q1 ∧
            (∀ (j : Fin 13) (hj : j.1 + 1 < 13),
              rowTgtBool false (wA j) = rowSrcBool false (wA ⟨j.1 + 1, hj⟩)) ∧
            ∑ j : Fin 13, scA (wA j) = s0
         then ∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wA j) else 0) ≤
      (PA13.atScore s0).toR q0 q1 := by
    intro s0 q0 q1
    have h1 := iterRightUp_walk_bound W hW wtMid hM 1 13 (by omega) PolyMat.one false scA
      (fun j => by unfold isLayoutB; simp [show ¬(14 ≤ 1 + j.1) by omega])
      (fun j => by omega) s0 q0 q1
    refine le_trans ?_ h1
    refine Finset.sum_le_sum fun wA _ => ?_
    simp only [show (13 : Nat) ≠ 0 by decide, ↓reduceDIte]
    by_cases hcond : (∀ j : Fin 13, wA j ≠ blockingIdx) ∧
        rowSrcBool false (wA ⟨0, by omega⟩) = q0 ∧
        rowTgtBool false (wA ⟨12, by omega⟩) = q1 ∧
        (∀ (j : Fin 13) (hj : j.1 + 1 < 13),
          rowTgtBool false (wA j) = rowSrcBool false (wA ⟨j.1 + 1, hj⟩)) ∧
        ∑ j : Fin 13, scA (wA j) = s0
    · rcases hcond with ⟨hblk, hsrc, htgt, hadj, hsc⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hblk, hsrc, htgt, hadj, hsc⟩),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hblk, htgt, hadj⟩), hsc, sub_self, hsrc]
      have hone : (PolyMat.one.atScore 0).toR q0 q0 = 1 := by
        simp [PolyMat.one, PolyMat.atScore, mat2Id_toR, matId]
      rw [hone, one_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      split_ifs
      · exact mul_nonneg (fpReal_nonneg _) (Finset.prod_nonneg fun _ _ => hW _ _)
      · exact le_refl 0
  have h2 := iterRightUp_walk_bound W hW wtMid hM 14 13 (by omega) PA13 true scB
    (fun j => by unfold isLayoutB; simp [show 14 ≤ 14 + j.1 by omega])
    (fun j => by omega) s p1 p27
  refine le_trans ?_ h2
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun wB _ => ?_
  simp only [show (13 : Nat) ≠ 0 by decide, ↓reduceDIte]
  by_cases hB : (∀ j : Fin 13, wB j ≠ blockingIdx) ∧
      rowTgtBool true (wB ⟨12, by omega⟩) = p27 ∧
      ∀ (j : Fin 13) (hj : j.1 + 1 < 13),
        rowTgtBool true (wB j) = rowSrcBool true (wB ⟨j.1 + 1, hj⟩)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hB)]
    have hsub := hPA13 (s - ∑ j : Fin 13, scB (wB j)) p1 (rowSrcBool true (wB ⟨0, by omega⟩))
    have hmul := mul_le_mul_of_nonneg_right hsub
      (Finset.prod_nonneg (s := Finset.univ) fun j _ => hW ⟨14 + j.1, by omega⟩ (wB j))
    refine le_trans ?_ hmul
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun wA _ => ?_
    have hiff : mid13Cond scA scB p1 p27 s (wA, wB) ↔
      ((∀ j : Fin 13, wA j ≠ blockingIdx) ∧
        rowSrcBool false (wA ⟨0, by omega⟩) = p1 ∧
        rowTgtBool false (wA ⟨12, by omega⟩) = rowSrcBool true (wB ⟨0, by omega⟩) ∧
        (∀ (j : Fin 13) (hj : j.1 + 1 < 13),
          rowTgtBool false (wA j) = rowSrcBool false (wA ⟨j.1 + 1, hj⟩)) ∧
        ∑ j : Fin 13, scA (wA j) = s - ∑ j : Fin 13, scB (wB j)) := by
      constructor
      · rintro ⟨h1, _, h3, h4, _, h6, _, h8⟩; exact ⟨h1, h3, h4, h6, by dsimp only at *; omega⟩
      · rintro ⟨h1, h3, h4, h6, h8⟩; exact ⟨h1, hB.1, h3, h4, hB.2.1, h6, hB.2.2, by dsimp only at *; omega⟩
    simp only [hiff]; split_ifs <;> simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hB)]
    have hzero : ∀ wA : Fin 13 → Fin 27, ¬mid13Cond scA scB p1 p27 s (wA, wB) :=
      fun _ h => hB ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
    exact le_of_eq (Finset.sum_eq_zero fun wA _ => ite_eq_right_of_eq_false _ _ (eq_false (hzero wA)))

private def sliceSA : Finset (Fin 28) := Finset.univ.filter fun t => 1 ≤ t.1 ∧ t.1 < 14
private def sliceSB : Finset (Fin 28) := Finset.univ.filter fun t => 14 ≤ t.1 ∧ t.1 < 27

private lemma sum_sliceSA_e28 (f : Fin 27 → Int) (i0 i27 : Fin 27)
    (wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27)) :
    ∑ t ∈ sliceSA, f (e28Split.symm (i0, wM, i27) t) = ∑ j : Fin 13, f (wM.1 j) := by
  refine Finset.sum_bij (fun t ht => ⟨t.1 - 1, by have := (Finset.mem_filter.1 ht).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun t1 ht1 t2 ht2 h => Fin.ext (by
      have := (Finset.mem_filter.1 ht1).2; have := (Finset.mem_filter.1 ht2).2
      have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun j _ => ⟨⟨1 + j.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun t ht => by
      have htr := (Finset.mem_filter.1 ht).2
      dsimp only [e28Split, Equiv.coe_fn_symm_mk]
      split_ifs <;> omega)

private lemma sum_sliceSB_e28 (f : Fin 27 → Int) (i0 i27 : Fin 27)
    (wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27)) :
    ∑ t ∈ sliceSB, f (e28Split.symm (i0, wM, i27) t) = ∑ j : Fin 13, f (wM.2 j) := by
  refine Finset.sum_bij (fun t ht => ⟨t.1 - 14, by have := (Finset.mem_filter.1 ht).2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun t1 ht1 t2 ht2 h => Fin.ext (by
      have := (Finset.mem_filter.1 ht1).2; have := (Finset.mem_filter.1 ht2).2
      have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun j _ => ⟨⟨14 + j.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun t ht => by
      have htr := (Finset.mem_filter.1 ht).2
      dsimp only [e28Split, Equiv.coe_fn_symm_mk]
      split_ifs <;> omega)

private lemma prod_28_e28 (W : Fin 28 → Fin 27 → ℝ) (i0 i27 : Fin 27)
    (wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27)) :
    ∏ t : Fin 28, W t (e28Split.symm (i0, wM, i27) t) =
      W ⟨0, by omega⟩ i0 *
        ((∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wM.1 j)) *
         (∏ j : Fin 13, W ⟨14 + j.1, by omega⟩ (wM.2 j))) *
        W ⟨27, by omega⟩ i27 := by
  have hpart : (Finset.univ : Finset (Fin 28)) =
      (({⟨0, by omega⟩} ∪ sliceSA) ∪ sliceSB) ∪ {⟨27, by omega⟩} := by
    ext t; simp only [sliceSA, sliceSB, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, true_and, true_iff, Fin.ext_iff]; omega
  have hd0A : Disjoint ({⟨0, by omega⟩} : Finset (Fin 28)) sliceSA := by
    rw [Finset.disjoint_singleton_left]; simp [sliceSA]
  have hd0AB : Disjoint ({⟨0, by omega⟩} ∪ sliceSA) sliceSB := by
    rw [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
    exact ⟨by simp [sliceSB], Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega⟩
  have hd27 : Disjoint (({⟨0, by omega⟩} ∪ sliceSA) ∪ sliceSB) ({⟨27, by omega⟩} : Finset (Fin 28)) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_union]; simp [sliceSA, sliceSB]
  rw [hpart, Finset.prod_union hd27, Finset.prod_union hd0AB, Finset.prod_union hd0A,
    Finset.prod_singleton, Finset.prod_singleton]
  have hp0 : W ⟨0, by omega⟩ (e28Split.symm (i0, wM, i27) ⟨0, by omega⟩) = W ⟨0, by omega⟩ i0 := by
    simp [e28Split]
  have hp27 : W ⟨27, by omega⟩ (e28Split.symm (i0, wM, i27) ⟨27, by omega⟩) = W ⟨27, by omega⟩ i27 := by
    simp [e28Split]
  have hpA : ∏ t ∈ sliceSA, W t (e28Split.symm (i0, wM, i27) t) =
      ∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wM.1 j) := by
    refine Finset.prod_bij (fun t ht => ⟨t.1 - 1, by have := (Finset.mem_filter.1 ht).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t1 ht1 t2 ht2 h => Fin.ext (by
        have := (Finset.mem_filter.1 ht1).2; have := (Finset.mem_filter.1 ht2).2
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j _ => ⟨⟨1 + j.1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun t ht => by
        have htr := (Finset.mem_filter.1 ht).2
        have ht_eq : (⟨1 + (t.1 - 1), by omega⟩ : Fin 28) = t := Fin.ext (by dsimp; omega)
        dsimp only [e28Split, Equiv.coe_fn_symm_mk]
        split_ifs <;> try omega
        rw [ht_eq])
  have hpB : ∏ t ∈ sliceSB, W t (e28Split.symm (i0, wM, i27) t) =
      ∏ j : Fin 13, W ⟨14 + j.1, by omega⟩ (wM.2 j) := by
    refine Finset.prod_bij (fun t ht => ⟨t.1 - 14, by have := (Finset.mem_filter.1 ht).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun t1 ht1 t2 ht2 h => Fin.ext (by
        have := (Finset.mem_filter.1 ht1).2; have := (Finset.mem_filter.1 ht2).2
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun j _ => ⟨⟨14 + j.1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun t ht => by
        have htr := (Finset.mem_filter.1 ht).2
        have ht_eq : (⟨14 + (t.1 - 14), by omega⟩ : Fin 28) = t := Fin.ext (by dsimp; omega)
        dsimp only [e28Split, Equiv.coe_fn_symm_mk]
        split_ifs <;> try omega
        rw [ht_eq])
  rw [hp0, hpA, hpB, hp27]; ring

private def score28Of (sc0 scA scB : Fin 27 → Int) (w : Fin 28 → Fin 27) : Int :=
  sc0 (w ⟨0, by omega⟩) +
    ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
      (if isLayoutB t then scB (w t) else scA (w t))

private def closed28Live (sc0 scA scB : Fin 27 → Int) (a b p0 : Bool) (s : Int)
    (w : Fin 28 → Fin 27) : Prop :=
  isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
  rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
  rowSrcBool false (w ⟨0, by omega⟩) = p0 ∧ score28Of sc0 scA scB w = s

private lemma polyMat_28_atScore_bound
    (W : Fin 28 → Fin 27 → ℝ) (hW : ∀ t i, 0 ≤ W t i)
    (wt0 wtMid wt27 : Fin 27 → Nat)
    (h0 : ∀ i, W ⟨0, by omega⟩ i ≤ fpReal (wt0 i))
    (hM : ∀ (t : Fin 28), t.1 ≠ 0 → t.1 ≠ 27 → ∀ i, W t i ≤ fpReal (wtMid i))
    (h27 : ∀ i, W ⟨27, by omega⟩ i ≤ fpReal (wt27 i))
    (sc0 scA scB : Fin 27 → Int) (a b : Bool) (s : Int) (p0 : Bool) :
    let tr0 := buildTrans false (fun i => i != blockingIdx && rowOutColor i == a) sc0 wt0
    let trA := buildTrans false (fun i => i != blockingIdx) scA wtMid
    let trB := buildTrans true  (fun i => i != blockingIdx) scB wtMid
    let tr27 := buildTrans true (fun i => i != blockingIdx && rowEmbColor i == b) scB wt27
    let P26 := PolyMat.iterRightUp trB 13 (PolyMat.iterRightUp trA 13 PolyMat.one)
    let R_ab := (P26.stepLeftUp tr0).stepRightUp tr27
    (∑ w : Fin 28 → Fin 27,
      if closed28Live sc0 scA scB a b p0 s w
      then ∏ t : Fin 28, W t (w t) else 0) ≤
    (R_ab.atScore s).toR p0 p0 := by
  intro tr0 trA trB tr27 P26 R_ab
  have hP26 := fun s' p1 p27 => polyMat_13_13_walk_bound W hW wtMid hM scA scB s' p1 p27
  refine le_trans ?_ ((P26.stepLeftUp tr0).le_atScore_stepRightUp tr27 s p0 p0)
  have hrhs_27 :
      (tr27.map fun p => matMul ((P26.stepLeftUp tr0).atScore (s - p.1)).toR p.2.toR p0 p0).sum =
      ∑ i27 : Fin 27,
        if i27 ≠ blockingIdx ∧ rowEmbColor i27 = b ∧ rowTgtBool true i27 = p0
        then ((P26.stepLeftUp tr0).atScore (s - scB i27)).toR p0 (rowSrcBool true i27) *
             fpReal (wt27 i27)
        else 0 := by
    change evalTrRight tr27 (fun d q => ((P26.stepLeftUp tr0).atScore (s - d)).toR p0 q) p0 = _
    rw [evalTrRight_buildTrans]
    refine Finset.sum_congr rfl fun i27 _ => ?_
    simp [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]
  rw [hrhs_27]
  have hstep_i27 : ∀ i27 : Fin 27,
      (∑ i0 : Fin 27, ∑ wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27),
        if closed28Live sc0 scA scB a b p0 s (e28Split.symm (i0, wM, i27))
        then ∏ t : Fin 28, W t (e28Split.symm (i0, wM, i27) t) else 0) ≤
      if i27 ≠ blockingIdx ∧ rowEmbColor i27 = b ∧ rowTgtBool true i27 = p0
      then ((P26.stepLeftUp tr0).atScore (s - scB i27)).toR p0 (rowSrcBool true i27) *
           fpReal (wt27 i27)
      else 0 := by
    intro i27
    by_cases hi27 : i27 ≠ blockingIdx ∧ rowEmbColor i27 = b ∧ rowTgtBool true i27 = p0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi27)]
      have hstepL := P26.le_atScore_stepLeftUp tr0 (s - scB i27) p0 (rowSrcBool true i27)
      have hl_eq :
          (tr0.map fun p => matMul p.2.toR (P26.atScore (s - scB i27 - p.1)).toR p0 (rowSrcBool true i27)).sum =
          ∑ i0 : Fin 27,
            if i0 ≠ blockingIdx ∧ rowOutColor i0 = a ∧ rowSrcBool false i0 = p0
            then fpReal (wt0 i0) *
                 (P26.atScore (s - scB i27 - sc0 i0)).toR (rowTgtBool false i0) (rowSrcBool true i27)
            else 0 := by
        change evalTrLeft tr0 (fun d q => (P26.atScore (s - scB i27 - d)).toR q (rowSrcBool true i27)) p0 = _
        rw [evalTrLeft_buildTrans]
        refine Finset.sum_congr rfl fun i0 _ => ?_
        simp [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]
      rw [hl_eq] at hstepL
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hstepL (fpReal_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i0 _ => ?_
      by_cases hi0 : i0 ≠ blockingIdx ∧ rowOutColor i0 = a ∧ rowSrcBool false i0 = p0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi0)]
        have hM_le := hP26 (s - scB i27 - sc0 i0) (rowTgtBool false i0) (rowSrcBool true i27)
        have hprod_le :
            W ⟨0, by omega⟩ i0 *
              (∑ wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27),
                if mid13Cond scA scB (rowTgtBool false i0) (rowSrcBool true i27) (s - scB i27 - sc0 i0) wM
                then (∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wM.1 j)) *
                     (∏ j : Fin 13, W ⟨14 + j.1, by omega⟩ (wM.2 j)) else 0) *
              W ⟨27, by omega⟩ i27 ≤
            fpReal (wt0 i0) *
              (P26.atScore (s - scB i27 - sc0 i0)).toR (rowTgtBool false i0) (rowSrcBool true i27) *
              fpReal (wt27 i27) := by
          have hsum_nn : 0 ≤ ∑ wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27),
              if mid13Cond scA scB (rowTgtBool false i0) (rowSrcBool true i27) (s - scB i27 - sc0 i0) wM
              then (∏ j : Fin 13, W ⟨1 + j.1, by omega⟩ (wM.1 j)) *
                   (∏ j : Fin 13, W ⟨14 + j.1, by omega⟩ (wM.2 j)) else 0 :=
            Finset.sum_nonneg fun _ _ => by
              split_ifs
              · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hW _ _) (Finset.prod_nonneg fun _ _ => hW _ _)
              · exact le_refl 0
          have h12 := mul_le_mul (h0 i0) hM_le hsum_nn (fpReal_nonneg _)
          exact mul_le_mul h12 (h27 i27) (hW _ _) (mul_nonneg (fpReal_nonneg _) (fpReal_nonneg _))
        refine le_trans ?_ hprod_le
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun wM _ => ?_
        by_cases hL : closed28Live sc0 scA scB a b p0 s (e28Split.symm (i0, wM, i27))
        · have hR : mid13Cond scA scB (rowTgtBool false i0) (rowSrcBool true i27) (s - scB i27 - sc0 i0) wM := by
            have hcl := (isClosedWalk_iff_bool _).1 hL.1
            refine ⟨fun j => by
                have hv := hL.2.1 ⟨1 + j.1, by omega⟩
                dsimp only [e28Split, Equiv.coe_fn_symm_mk] at hv
                split_ifs at hv <;> try omega
                simpa using hv,
              fun j => by
                have hv := hL.2.1 ⟨14 + j.1, by omega⟩
                dsimp only [e28Split, Equiv.coe_fn_symm_mk] at hv
                split_ifs at hv <;> try omega
                simpa using hv,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [e28Split, nextStep, isLayoutB] using (hcl ⟨0, by omega⟩).symm
            · simpa [e28Split, nextStep, isLayoutB] using hcl ⟨13, by omega⟩
            · simpa [e28Split, nextStep, isLayoutB] using hcl ⟨26, by omega⟩
            · intro j hj
              have h1 := hcl ⟨1 + j.1, by omega⟩
              rw [show nextStep ⟨1 + j.1, by omega⟩ = ⟨1 + (j.1 + 1), by omega⟩ from
                Fin.ext (by dsimp [nextStep]; omega)] at h1
              have hlay1 : isLayoutB ⟨1 + j.1, by omega⟩ = false := by
                unfold isLayoutB; simp [show ¬(14 ≤ 1 + j.1) by omega]
              have hlay2 : isLayoutB ⟨1 + (j.1 + 1), by omega⟩ = false := by
                unfold isLayoutB; simp [show ¬(14 ≤ 1 + (j.1 + 1)) by omega]
              rw [hlay1, hlay2] at h1
              simpa [e28Split, show 1 + j.1 < 14 by omega, show 1 + (j.1 + 1) < 14 by omega] using h1
            · intro j hj
              have h1 := hcl ⟨14 + j.1, by omega⟩
              rw [show nextStep ⟨14 + j.1, by omega⟩ = ⟨14 + (j.1 + 1), by omega⟩ from
                Fin.ext (by dsimp [nextStep]; omega)] at h1
              have hlay1 : isLayoutB ⟨14 + j.1, by omega⟩ = true := by
                unfold isLayoutB; simp [show 14 ≤ 14 + j.1 by omega]
              have hlay2 : isLayoutB ⟨14 + (j.1 + 1), by omega⟩ = true := by
                unfold isLayoutB; simp [show 14 ≤ 14 + (j.1 + 1) by omega]
              rw [hlay1, hlay2] at h1
              simpa [e28Split, show ¬(14 + j.1 < 14) by omega, show 14 + j.1 < 27 by omega,
                show ¬(14 + (j.1 + 1) < 14) by omega, show 14 + (j.1 + 1) < 27 by omega] using h1
            · have hsc := hL.2.2.2.2.2
              dsimp only [score28Of] at hsc
              have h0v : e28Split.symm (i0, wM, i27) ⟨0, by omega⟩ = i0 := by simp [e28Split]
              rw [h0v] at hsc
              have hpart : Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1) =
                  (sliceSA ∪ sliceSB) ∪ {⟨27, by omega⟩} := by
                ext t; simp only [sliceSA, sliceSB, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]; omega
              have hd1 : Disjoint sliceSA sliceSB := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
              have hd2 : Disjoint (sliceSA ∪ sliceSB) ({⟨27, by omega⟩} : Finset (Fin 28)) := by
                rw [Finset.disjoint_singleton_right, Finset.mem_union]; simp [sliceSA, sliceSB]
              rw [hpart, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton] at hsc
              have hSA_eq : ∑ t ∈ sliceSA, (if isLayoutB t then scB (e28Split.symm (i0, wM, i27) t)
                  else scA (e28Split.symm (i0, wM, i27) t)) = ∑ j : Fin 13, scA (wM.1 j) := by
                rw [Finset.sum_congr rfl fun t ht => by
                  have htr := (Finset.mem_filter.1 ht).2
                  have hlb : isLayoutB t = false := by unfold isLayoutB; simp [show ¬(14 ≤ t.1) by omega]
                  rw [hlb]]
                exact sum_sliceSA_e28 scA i0 i27 wM
              have hSB_eq : ∑ t ∈ sliceSB, (if isLayoutB t then scB (e28Split.symm (i0, wM, i27) t)
                  else scA (e28Split.symm (i0, wM, i27) t)) = ∑ j : Fin 13, scB (wM.2 j) := by
                rw [Finset.sum_congr rfl fun t ht => by
                  have htr := (Finset.mem_filter.1 ht).2
                  have hlb : isLayoutB t = true := by unfold isLayoutB; simp [htr.1]
                  rw [hlb]]
                exact sum_sliceSB_e28 scB i0 i27 wM
              have h27_eq : (if isLayoutB ⟨27, by omega⟩ then scB (e28Split.symm (i0, wM, i27) ⟨27, by omega⟩)
                  else scA (e28Split.symm (i0, wM, i27) ⟨27, by omega⟩)) = scB i27 := by
                simp [isLayoutB, e28Split]
              rw [hSA_eq, hSB_eq, h27_eq] at hsc; omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hL), ite_eq_left_of_eq_true _ _ (eq_true hR),
            prod_28_e28]
        · simp only [hL, ↓reduceIte]
          split_ifs
          · exact mul_nonneg (mul_nonneg (hW _ _) (mul_nonneg (Finset.prod_nonneg fun _ _ => hW _ _)
              (Finset.prod_nonneg fun _ _ => hW _ _))) (hW _ _)
          · simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun wM _ => ?_)
        have hnot : ¬closed28Live sc0 scA scB a b p0 s (e28Split.symm (i0, wM, i27)) := fun h => hi0
          ⟨by simpa [e28Split] using h.2.1 ⟨0, by omega⟩,
           by simpa [e28Split] using h.2.2.1, by simpa [e28Split] using h.2.2.2.2.1⟩
        exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hi27)]
      refine le_of_eq (Finset.sum_eq_zero fun i0 _ => Finset.sum_eq_zero fun wM _ => ?_)
      have hnot : ¬closed28Live sc0 scA scB a b p0 s (e28Split.symm (i0, wM, i27)) := by
        intro h; apply hi27
        have hcl := (isClosedWalk_iff_bool _).1 h.1 ⟨27, by omega⟩
        have hwrap : rowTgtBool true i27 = rowSrcBool false i0 := by
          simpa [e28Split, nextStep, isLayoutB] using hcl
        exact ⟨by simpa [e28Split] using h.2.1 ⟨27, by omega⟩,
          by simpa [e28Split] using h.2.2.2.1,
          hwrap.trans (by simpa [e28Split] using h.2.2.2.2.1)⟩
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hreord :
      (∑ w : Fin 28 → Fin 27,
        if closed28Live sc0 scA scB a b p0 s w
        then ∏ t : Fin 28, W t (w t) else 0) =
      ∑ i27 : Fin 27, ∑ i0 : Fin 27, ∑ wM : (Fin 13 → Fin 27) × (Fin 13 → Fin 27),
        if closed28Live sc0 scA scB a b p0 s (e28Split.symm (i0, wM, i27))
        then ∏ t : Fin 28, W t (e28Split.symm (i0, wM, i27) t) else 0 := by
    rw [← Equiv.sum_comp e28Split.symm, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun i0 _ => Fintype.sum_prod_type _) ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ((Fin 13 → Fin 27) × (Fin 13 → Fin 27))))
      (t := (Finset.univ : Finset (Fin 27)))]
    rw [Finset.sum_comm]
  rw [hreord]
  exact Finset.sum_le_sum fun i27 _ => hstep_i27 i27

/-- **1D Shifted-Score Exact Walk Sum Upper Bound** via `PolyMat` (`P_26` shared, `stepLeftUp`, `stepRightUp`). -/
theorem sum_liveBad_le_polyMat
    (W : Fin 28 → Fin 27 → ℝ) (hW : ∀ t i, 0 ≤ W t i)
    (wt0 wtMid wt27 : Fin 27 → Nat)
    (h0 : ∀ i, W ⟨0, by omega⟩ i ≤ fpReal (wt0 i))
    (hM : ∀ (t : Fin 28), t.1 ≠ 0 → t.1 ≠ 27 → ∀ i, W t i ≤ fpReal (wtMid i))
    (h27 : ∀ i, W ⟨27, by omega⟩ i ≤ fpReal (wt27 i))
    (sc0 scA scB : Fin 27 → Int)
    (a b : Bool) (badPred : Int → Bool) :
    let tr0 := buildTrans false (fun i => i != blockingIdx && rowOutColor i == a) sc0 wt0
    let trA := buildTrans false (fun i => i != blockingIdx) scA wtMid
    let trB := buildTrans true  (fun i => i != blockingIdx) scB wtMid
    let tr27 := buildTrans true (fun i => i != blockingIdx && rowEmbColor i == b) scB wt27
    let P26 := PolyMat.iterRightUp trB 13 (PolyMat.iterRightUp trA 13 PolyMat.one)
    let R_ab := (P26.stepLeftUp tr0).stepRightUp tr27
    (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
         rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
         badPred (sc0 (w ⟨0, by omega⟩) +
           ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
             (if isLayoutB t then scB (w t) else scA (w t))) = true
      then ∏ t : Fin 28, W t (w t) else 0) ≤
      fpReal (R_ab.sumBadTrace badPred) := by
  intro tr0 trA trB tr27 P26 R_ab
  let scoreOf (w : Fin 28 → Fin 27) : Int :=
    sc0 (w ⟨0, by omega⟩) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1),
        (if isLayoutB t then scB (w t) else scA (w t))
  have hAtScore := fun s p0 => polyMat_28_atScore_bound W hW wt0 wtMid wt27 h0 hM h27 sc0 scA scB a b s p0
  let M : Nat := ∑ i : Fin 27, ((sc0 i).natAbs + (scA i).natAbs + (scB i).natAbs)
  let B : Nat := 28 * M
  have hbound : ∀ w : Fin 28 → Fin 27, -(B : Int) ≤ scoreOf w ∧ scoreOf w ≤ (B : Int) := by
    intro w
    have h0b : -(M : Int) ≤ sc0 (w ⟨0, by omega⟩) ∧ sc0 (w ⟨0, by omega⟩) ≤ (M : Int) := by
      have hle : (sc0 (w ⟨0, by omega⟩)).natAbs ≤ M :=
        le_trans (by omega : (sc0 (w ⟨0, by omega⟩)).natAbs ≤
            (sc0 (w ⟨0, by omega⟩)).natAbs + (scA (w ⟨0, by omega⟩)).natAbs + (scB (w ⟨0, by omega⟩)).natAbs)
          (Finset.single_le_sum (f := fun i : Fin 27 => (sc0 i).natAbs + (scA i).natAbs + (scB i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have h1 : -((sc0 (w ⟨0, by omega⟩)).natAbs : Int) ≤ sc0 (w ⟨0, by omega⟩) := by omega
      have h2 : sc0 (w ⟨0, by omega⟩) ≤ ((sc0 (w ⟨0, by omega⟩)).natAbs : Int) := by omega
      omega
    have hstepb : ∀ t : Fin 28,
        -(M : Int) ≤ (if isLayoutB t then scB (w t) else scA (w t)) ∧
        (if isLayoutB t then scB (w t) else scA (w t)) ≤ (M : Int) := fun t => by
      have hleA : (scA (w t)).natAbs ≤ M :=
        le_trans (by omega : (scA (w t)).natAbs ≤ (sc0 (w t)).natAbs + (scA (w t)).natAbs + (scB (w t)).natAbs)
          (Finset.single_le_sum (f := fun i : Fin 27 => (sc0 i).natAbs + (scA i).natAbs + (scB i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      have hleB : (scB (w t)).natAbs ≤ M :=
        le_trans (by omega : (scB (w t)).natAbs ≤ (sc0 (w t)).natAbs + (scA (w t)).natAbs + (scB (w t)).natAbs)
          (Finset.single_le_sum (f := fun i : Fin 27 => (sc0 i).natAbs + (scA i).natAbs + (scB i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
      cases isLayoutB t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : -((scA (w t)).natAbs : Int) ≤ scA (w t) := by omega
        have h2 : scA (w t) ≤ ((scA (w t)).natAbs : Int) := by omega
        omega
      · simp only [↓reduceIte]
        have h1 : -((scB (w t)).natAbs : Int) ≤ scB (w t) := by omega
        have h2 : scB (w t) ≤ ((scB (w t)).natAbs : Int) := by omega
        omega
    let S1 := Finset.univ.filter (fun t : Fin 28 => 1 ≤ t.1)
    have hcard : S1.card ≤ 27 := by
      have hsub : S1 ⊆ Finset.univ.erase ⟨0, by omega⟩ := fun t ht => by
        rw [Finset.mem_filter] at ht; rw [Finset.mem_erase]
        exact ⟨fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega, Finset.mem_univ _⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hsum_lo : ∑ _t ∈ S1, (-(M : Int)) ≤ ∑ t ∈ S1, (if isLayoutB t then scB (w t) else scA (w t)) :=
      Finset.sum_le_sum fun t _ => (hstepb t).1
    have hsum_hi : ∑ t ∈ S1, (if isLayoutB t then scB (w t) else scA (w t)) ≤ ∑ _t ∈ S1, (M : Int) :=
      Finset.sum_le_sum fun t _ => (hstepb t).2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lo hsum_hi
    have hB_eq : (B : Int) = 28 * (M : Int) := Nat.cast_mul 28 M
    have hcard_le : ((S1.card : Nat) : Int) * (M : Int) ≤ 27 * (M : Int) := by nlinarith
    change -(B : Int) ≤ sc0 (w ⟨0, by omega⟩) + ∑ t ∈ S1, (if isLayoutB t then scB (w t) else scA (w t)) ∧
      sc0 (w ⟨0, by omega⟩) + ∑ t ∈ S1, (if isLayoutB t then scB (w t) else scA (w t)) ≤ (B : Int)
    constructor <;> nlinarith
  let BadS : Finset Int := (Finset.Icc (-(B : Int)) (B : Int)).filter fun s => badPred s = true
  have hsum_bad :
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
           rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
           badPred (scoreOf w) = true
        then ∏ t : Fin 28, W t (w t) else 0) =
      ∑ s ∈ BadS,
        ((∑ w : Fin 28 → Fin 27,
          if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
             rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
             rowSrcBool false (w ⟨0, by omega⟩) = false ∧ scoreOf w = s
          then ∏ t : Fin 28, W t (w t) else 0) +
         (∑ w : Fin 28 → Fin 27,
          if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
             rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
             rowSrcBool false (w ⟨0, by omega⟩) = true ∧ scoreOf w = s
          then ∏ t : Fin 28, W t (w t) else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hb : badPred (scoreOf w) = true
    · have hmem : scoreOf w ∈ BadS :=
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hbound w), hb⟩
      rw [Finset.sum_eq_single (scoreOf w)]
      · cases rowSrcBool false (w ⟨0, by omega⟩) <;> simp [hb]
      · intro s _ hs; simp [hs.symm]
      · intro h; exact absurd hmem h
    · have hnot : ¬(isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
          rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
          badPred (scoreOf w) = true) := fun h => hb h.2.2.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      symm; refine Finset.sum_eq_zero fun s hs => ?_
      have hne : scoreOf w ≠ s := fun he => hb (he ▸ (Finset.mem_filter.1 hs).2)
      simp [hne]
  change (∑ w : Fin 28 → Fin 27,
      if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
         rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
         badPred (scoreOf w) = true
      then ∏ t : Fin 28, W t (w t) else 0) ≤ _
  have hAtScore' : ∀ s (p0 : Bool),
      (∑ w : Fin 28 → Fin 27,
        if isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
           rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
           rowSrcBool false (w ⟨0, by omega⟩) = p0 ∧ scoreOf w = s
        then ∏ t : Fin 28, W t (w t) else 0) ≤ (R_ab.atScore s).toR p0 p0 := by
    intro s p0
    refine le_trans ?_ (hAtScore s p0)
    refine Finset.sum_le_sum fun w _ => ?_
    have heq : (isClosedWalk w ∧ (∀ t : Fin 28, w t ≠ blockingIdx) ∧
        rowOutColor (w ⟨0, by omega⟩) = a ∧ rowEmbColor (w ⟨27, by omega⟩) = b ∧
        rowSrcBool false (w ⟨0, by omega⟩) = p0 ∧ scoreOf w = s) ↔
        closed28Live sc0 scA scB a b p0 s w := Iff.rfl
    by_cases hc : closed28Live sc0 scA scB a b p0 s w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (heq.2 hc)),
          ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt heq.1 hc)),
          ite_eq_right_of_eq_false _ _ (eq_false hc)]
  rw [hsum_bad]
  exact le_trans
    (Finset.sum_le_sum fun s _ => add_le_add (hAtScore' s false) (hAtScore' s true))
    (R_ab.sum_bad_le_sumBadTrace badPred BadS fun s hs => (Finset.mem_filter.1 hs).2)

end
end C4aCapSet
