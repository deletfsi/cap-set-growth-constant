module

public import CapSetLowerBound.WindowPreAcceptAndMartingale

@[expose] public section

namespace C4aCapSet

section
/-! ### Soundness: `WindowAccept` & `PreAccept → FullColRank ∧ MatchHit` -/

private lemma winMask_eq_of_mem_iff {n1 n2 : ℕ} (u1 u2 w : ℕ)
    (P1 : Finset (Fin n1)) (P2 : Finset (Fin n2))
    (hiff : ∀ q < w, (∃ h1 : u1 + q < n1, (⟨u1 + q, h1⟩ : Fin n1) ∈ P1) ↔
      (∃ h2 : u2 + q < n2, (⟨u2 + q, h2⟩ : Fin n2) ∈ P2)) :
    winMask u1 w P1 = winMask u2 w P2 := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : q < w
  · rw [← maskHas_eq_testBit, ← maskHas_eq_testBit]
    have h1 := maskHas_winMask u1 w P1 hq
    have h2 := maskHas_winMask u2 w P2 hq
    cases hm1 : maskHas (winMask u1 w P1) q <;> cases hm2 : maskHas (winMask u2 w P2) q
    · rfl
    · have := h1.2 ((hiff q hq).2 (h2.1 hm2)); rw [hm1] at this; cases this
    · have := h2.2 ((hiff q hq).1 (h1.1 hm1)); rw [hm2] at this; cases this
    · rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (winMask_lt u1 w P1) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (winMask_lt u2 w P2) (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma winMask_succ_split {r rem : ℕ}
    (P : Finset (Fin (r + (rem + 1)))) (P' : Finset (Fin (r + rem)))
    (hsh : ∀ i : Fin (r + rem), i.succ ∈ P ↔ i ∈ P') :
    winMask 0 (rem + 1) P = (if (0 : Fin (r + (rem + 1))) ∈ P then 1 else 0) + 2 * winMask 0 rem P' := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : q < rem + 1
  · rw [← maskHas_eq_testBit]
    cases q with
    | zero =>
      have hm0 := maskHas_winMask 0 (rem + 1) P (j := 0) (by omega)
      rw [Nat.testBit_zero]
      by_cases h0P : (0 : Fin (r + (rem + 1))) ∈ P
      · rw [hm0.2 ⟨by omega, h0P⟩]; simp [h0P]
      · have hf : maskHas (winMask 0 (rem + 1) P) 0 = false := by
          cases h : maskHas (winMask 0 (rem + 1) P) 0
          · rfl
          · rcases hm0.1 h with ⟨_, hp⟩; exact absurd hp h0P
        rw [hf]; simp [h0P]
    | succ q' =>
      have hm1 := maskHas_winMask 0 (rem + 1) P (j := q' + 1) hq
      have hm2 := maskHas_winMask 0 rem P' (j := q') (by omega)
      have hdiv : ((if (0 : Fin (r + (rem + 1))) ∈ P then 1 else 0) + 2 * winMask 0 rem P') / 2 =
          winMask 0 rem P' := by split_ifs <;> omega
      rw [← Nat.testBit_div_two, hdiv, ← maskHas_eq_testBit]
      have hlt1 : 0 + (q' + 1) < r + (rem + 1) := by omega
      have hlt2 : 0 + q' < r + rem := by omega
      have heq_idx : (⟨0 + (q' + 1), hlt1⟩ : Fin (r + (rem + 1))) = (⟨0 + q', hlt2⟩ : Fin (r + rem)).succ :=
        Fin.ext (by simp)
      cases h1 : maskHas (winMask 0 (rem + 1) P) (q' + 1) <;>
      cases h2 : maskHas (winMask 0 rem P') q'
      · rfl
      · rcases hm2.1 h2 with ⟨_, hp'⟩
        have := hm1.2 ⟨hlt1, heq_idx ▸ (hsh ⟨0 + q', hlt2⟩).2 hp'⟩; rw [h1] at this; cases this
      · rcases hm1.1 h1 with ⟨_, hp⟩
        have := hm2.2 ⟨hlt2, (hsh ⟨0 + q', hlt2⟩).1 (heq_idx ▸ hp)⟩; rw [h2] at this; cases this
      · rfl
  · have hlt_lhs : winMask 0 (rem + 1) P < 2 ^ (rem + 1) := winMask_lt 0 (rem + 1) P
    have hlt_rhs : (if (0 : Fin (r + (rem + 1))) ∈ P then 1 else 0) + 2 * winMask 0 rem P' <
        2 ^ (rem + 1) := by have := winMask_lt 0 rem P'; rw [Nat.pow_succ']; split_ifs <;> omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_lhs (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_rhs (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Soundness of `WindowAccept`: yields full-rank annihilation of `K`, exact window bitmask match,
and relative departure inside `[0, w - 1]`. -/
lemma windowAccept_sound {s : ℕ} (tbl : List (ℕ × ℕ)) (r_tail : ℕ) :
    ∀ (rem j mask : ℕ) (dep : Option ℕ)
      (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2)
      (N : Matrix (Fin (r_tail + rem)) (Fin (s + 1)) (ZMod 2)),
      mask < 2 ^ j →
      WindowAccept tbl r_tail rem j mask dep K x0 N →
      (∀ x ∈ K, (∀ i : Fin (r_tail + rem), dotProduct (rowA N i) x = 0) → x = 0) ∧
      ∃ t : ℕ,
        lookupTable tbl (mask + 2 ^ j * winMask 0 rem (relPivots K N)) = some t ∧
        (match dep with
         | some d0 => t = d0
         | none => ∃ (hd : t - j < rem), j ≤ t ∧ IsRelDep K x0 N ⟨t - j, by omega⟩) := by
  intro rem; induction rem with
  | zero =>
    intro j mask dep K x0 N _ hacc
    unfold WindowAccept at hacc
    rcases hacc with ⟨hmatch, hann⟩
    refine ⟨hann, ?_⟩
    have hwm : winMask 0 0 (relPivots K N) = 0 := rfl
    rw [hwm, mul_zero, add_zero]
    cases hl : lookupTable tbl mask with
    | none => rw [hl] at hmatch; cases hmatch
    | some t =>
      cases dep with
      | none => rw [hl] at hmatch; cases hmatch
      | some d0 => rw [hl] at hmatch; exact ⟨t, rfl, hmatch⟩
  | succ rem ih =>
    intro j mask dep K x0 N hmlt hacc
    unfold WindowAccept at hacc
    by_cases hperp : rowA N 0 ∉ perpSubspace K
    · simp only [hperp] at hacc
      set K' := K ⊓ LinearMap.ker (dotLin (rowA N 0))
      set u := (exists_affine_lift K x0 hperp (colC N 0)).choose
      have hu_spec := (exists_affine_lift K x0 hperp (colC N 0)).choose_spec
      have hms_lt : maskSet mask j < 2 ^ (j + 1) := by unfold maskSet; rw [Nat.pow_succ']; omega
      rcases ih (j + 1) (maskSet mask j) dep K' (x0 + u) (tailMat N) hms_lt hacc with ⟨hann', t, hlu, hdep⟩
      have hann : ∀ x ∈ K, (∀ i : Fin (r_tail + (rem + 1)), dotProduct (rowA N i) x = 0) → x = 0 :=
        fun x hxK h0 => hann' x ⟨hxK, h0 0⟩ fun i => h0 i.succ
      have h0in : (0 : Fin (r_tail + (rem + 1))) ∈ relPivots K N := (mem_relPivots_zero_iff K N).2 hperp
      have hwm := winMask_succ_split (relPivots K N) (relPivots K' (tailMat N)) (mem_relPivots_succ_iff K N)
      have hmask_eq : maskSet mask j + 2 ^ (j + 1) * winMask 0 rem (relPivots K' (tailMat N)) =
          mask + 2 ^ j * winMask 0 (rem + 1) (relPivots K N) := by
        rw [hwm]; simp only [h0in, ↓reduceIte]; unfold maskSet; rw [Nat.pow_succ']; ring
      rw [hmask_eq] at hlu
      refine ⟨hann, t, hlu, ?_⟩
      cases dep with
      | some d0 => exact hdep
      | none =>
        rcases hdep with ⟨hd_lt, hj_le, hrel⟩
        refine ⟨by omega, by omega, ?_⟩
        have hidx : (⟨t - j, by omega⟩ : Fin (r_tail + (rem + 1))) = (⟨t - (j + 1), by omega⟩ : Fin (r_tail + rem)).succ :=
          Fin.ext (by simp; omega)
        rw [hidx]; exact isRelDep_succ_of_not_perp K x0 N hu_spec.1 hu_spec.2 _ hrel
    · simp only [hperp, ↓reduceDIte] at hacc
      have hin : rowA N 0 ∈ perpSubspace K := not_not.1 hperp
      have hK_eq : K ⊓ LinearMap.ker (dotLin (rowA N 0)) = K :=
        le_antisymm inf_le_left (le_inf (le_refl K) fun x hx => hin x hx)
      have h0out : (0 : Fin (r_tail + (rem + 1))) ∉ relPivots K N := by
        rw [mem_relPivots_zero_iff]; exact hperp
      have hwm := winMask_succ_split (relPivots K N) (relPivots K (tailMat N)) fun i => by
        rw [mem_relPivots_succ_iff, hK_eq]
      have hmask_eq : mask + 2 ^ (j + 1) * winMask 0 rem (relPivots K (tailMat N)) =
          mask + 2 ^ j * winMask 0 (rem + 1) (relPivots K N) := by
        rw [hwm]; simp only [h0out, ↓reduceIte, zero_add, Nat.pow_succ']; ring
      have hmlt' : mask < 2 ^ (j + 1) := lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by omega) (by omega))
      cases dep with
      | some d0 =>
        rcases ih (j + 1) mask (some d0) K x0 (tailMat N) hmlt' hacc with ⟨hann', t, hlu, htd⟩
        rw [hmask_eq] at hlu
        exact ⟨fun x hxK h0 => hann' x hxK fun i => h0 i.succ, t, hlu, htd⟩
      | none =>
        dsimp only at hacc
        by_cases hc0 : colC N 0 = dotProduct (rowA N 0) x0
        · simp only [hc0, ↓reduceIte] at hacc
          rcases ih (j + 1) mask none K x0 (tailMat N) hmlt' hacc with ⟨hann', t, hlu, hd_lt, hj_le, hrel⟩
          rw [hmask_eq] at hlu
          refine ⟨fun x hxK h0 => hann' x hxK fun i => h0 i.succ, t, hlu, by omega, by omega, ?_⟩
          have hidx : (⟨t - j, by omega⟩ : Fin (r_tail + (rem + 1))) = (⟨t - (j + 1), by omega⟩ : Fin (r_tail + rem)).succ :=
            Fin.ext (by simp; omega)
          rw [hidx]; exact isRelDep_succ_of_perp K x0 N hin hc0 _ hrel
        · simp only [hc0, ↓reduceIte] at hacc
          rcases ih (j + 1) mask (some j) K x0 (tailMat N) hmlt' hacc with ⟨hann', t, hlu, htj⟩
          rw [hmask_eq] at hlu; subst htj
          refine ⟨fun x hxK h0 => hann' x hxK fun i => h0 i.succ, t, hlu, by omega, le_refl t, ?_⟩
          have hidx : (⟨t - t, by omega⟩ : Fin (r_tail + (rem + 1))) = 0 := Fin.ext (by simp)
          rw [hidx]; exact isRelDep_zero_of_perp K x0 N hin hc0

/-- Soundness of `PreAccept`: yields full-rank annihilation of `K`, exact anchor `u`,
exact window lookup match, and relative departure at `d = u + t`. -/
lemma preAccept_sound {s : ℕ} (tbl : List (ℕ × ℕ)) (m w : ℕ) :
    ∀ (k : ℕ) (K : Submodule (ZMod 2) (Fin s → ZMod 2)) (x0 : Fin s → ZMod 2)
      (N : Matrix (Fin k) (Fin (s + 1)) (ZMod 2)),
      m ≤ (pivotRows K).card →
      PreAccept tbl m w k K x0 N →
      (∀ x ∈ K, (∀ i : Fin k, dotProduct (rowA N i) x = 0) → x = 0) ∧
      ∃ (u : ℕ) (t : ℕ) (hut : u + t < k),
        u + w ≤ k ∧
        ((pivotRows K).card = m → u = 0) ∧
        (m < (pivotRows K).card →
          1 ≤ u ∧
          ((relPivots K N).filter fun r : Fin k => r.val < u).card = (pivotRows K).card - m ∧
          (⟨u - 1, by omega⟩ : Fin k) ∈ relPivots K N) ∧
        t < w ∧
        lookupTable tbl (winMask u w (relPivots K N)) = some t ∧
        IsRelDep K x0 N ⟨u + t, hut⟩ := by
  intro k; induction k with
  | zero => intro _ _ _ _ h; cases h
  | succ k ih =>
    intro K x0 N hKm hacc
    dsimp only [PreAccept] at hacc
    by_cases hle : w ≤ k + 1
    swap
    · simp only [hle, ↓reduceDIte] at hacc
    simp only [hle, ↓reduceDIte] at hacc
    by_cases heq : (pivotRows K).card = m
    · simp only [heq, ↓reduceIte] at hacc
      set N' := castRows (show k + 1 = k + 1 - w + w by omega) N
      rcases windowAccept_sound tbl (k + 1 - w) w 0 0 none K x0 N' (by norm_num) hacc with
        ⟨hann', t, hlu, htw, _, hdep'⟩
      simp only [pow_zero, one_mul, zero_add, Nat.sub_zero] at hlu hdep'
      have hcast_piv : ∀ r : Fin (k + 1 - w + w),
          r ∈ relPivots K N' ↔ Fin.cast (by omega) r ∈ relPivots K N := by
        classical
        intro r; simp only [relPivots, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨x, hx, hlt, hne⟩ <;> refine ⟨x, hx, fun r' hr' => ?_, ?_⟩
        · exact hlt (Fin.cast (by omega) r') hr'
        · exact hne
        · exact hlt (Fin.cast (by omega) r') hr'
        · exact hne
      have hwm_eq : winMask 0 w (relPivots K N') = winMask 0 w (relPivots K N) := by
        refine winMask_eq_of_mem_iff 0 0 w _ _ fun q hq => ?_
        constructor <;> rintro ⟨hb, hp⟩
        · exact ⟨by omega, (hcast_piv ⟨0 + q, hb⟩).1 hp⟩
        · exact ⟨by omega, (hcast_piv ⟨0 + q, by omega⟩).2 hp⟩
      rw [hwm_eq] at hlu
      have hann : ∀ x ∈ K, (∀ i : Fin (k + 1), dotProduct (rowA N i) x = 0) → x = 0 :=
        fun x hx h0 => hann' x hx fun i => h0 (Fin.cast (by omega) i)
      have hdep : IsRelDep K x0 N ⟨0 + t, by omega⟩ := by
        rcases hdep' with ⟨⟨y, hy, hlt⟩, hne⟩
        refine ⟨⟨y, hy, fun r' hr' => hlt (Fin.cast (by omega) r') (by simpa [Fin.lt_def] using hr')⟩,
          fun y hy hlt' => ?_⟩
        have hne' := hne y hy fun r' hr' => hlt' (Fin.cast (by omega) r') (by simpa [Fin.lt_def] using hr')
        have hrow : rowA N' ⟨t, by omega⟩ = rowA N ⟨0 + t, by omega⟩ := by funext j; simp [N', castRows, rowA]
        have hcol : colC N' ⟨t, by omega⟩ = colC N ⟨0 + t, by omega⟩ := by simp [N', castRows, colC]
        rwa [hrow, hcol] at hne'
      exact ⟨hann, 0, t, by omega, by omega, fun _ => rfl, fun hgt => absurd heq (ne_of_gt hgt), htw, hlu, hdep⟩
    · simp only [heq, ↓reduceIte] at hacc
      have hgt : m < (pivotRows K).card := lt_of_le_of_ne hKm (Ne.symm heq)
      have hwm_shift : ∀ (P : Finset (Fin (k + 1))) (P' : Finset (Fin k)) (u' : ℕ),
          (∀ i : Fin k, i.succ ∈ P ↔ i ∈ P') → winMask u' w P' = winMask (u' + 1) w P := by
        intro P P' u' hsh
        refine winMask_eq_of_mem_iff u' (u' + 1) w P' P fun q hq => ?_
        constructor <;> rintro ⟨hb, hp⟩
        · have heq_f : (⟨u' + q, hb⟩ : Fin k).succ = ⟨u' + 1 + q, by omega⟩ := Fin.ext (by simp; omega)
          exact ⟨by omega, heq_f ▸ (hsh ⟨u' + q, hb⟩).2 hp⟩
        · have h1b : u' + q < k := by omega
          have heq_f : (⟨u' + q, h1b⟩ : Fin k).succ = ⟨u' + 1 + q, hb⟩ := Fin.ext (by simp; omega)
          exact ⟨h1b, (hsh ⟨u' + q, h1b⟩).1 (heq_f ▸ hp)⟩
      have hcard_shift : ∀ (P : Finset (Fin (k + 1))) (P' : Finset (Fin k)) (u' : ℕ),
          (∀ i : Fin k, i.succ ∈ P ↔ i ∈ P') →
          (P.filter fun r : Fin (k + 1) => r.val < u' + 1).card =
            (if (0 : Fin (k + 1)) ∈ P then 1 else 0) + (P'.filter fun r : Fin k => r.val < u').card := by
        intro P P' u' hsh
        have heq_set : P.filter (fun r : Fin (k + 1) => r.val < u' + 1) =
            (if (0 : Fin (k + 1)) ∈ P then {0} else ∅) ∪
            (P'.filter fun r : Fin k => r.val < u').image Fin.succ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          refine Fin.cases ?_ (fun i => ?_) r
          · split_ifs with h0 <;> simp [h0]
          · have hne0 : i.succ ≠ 0 := Fin.succ_ne_zero i
            split_ifs with h0
            · simp only [Finset.mem_singleton, hne0, false_or]; constructor
              · intro ⟨hiP, hlt⟩; exact ⟨i, ⟨(hsh i).1 hiP, by simp at hlt; omega⟩, rfl⟩
              · rintro ⟨j, ⟨hjP, hlt⟩, hjeq⟩; have := Fin.succ_injective _ hjeq; subst this
                exact ⟨(hsh j).2 hjP, by simp; omega⟩
            · simp only [Finset.notMem_empty, false_or]; constructor
              · intro ⟨hiP, hlt⟩; exact ⟨i, ⟨(hsh i).1 hiP, by simp at hlt; omega⟩, rfl⟩
              · rintro ⟨j, ⟨hjP, hlt⟩, hjeq⟩; have := Fin.succ_injective _ hjeq; subst this
                exact ⟨(hsh j).2 hjP, by simp; omega⟩
        rw [heq_set, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Fin.succ_injective _)]
        · split_ifs <;> simp
        · rw [Finset.disjoint_left]; intro r hr1 hr2
          rcases Finset.mem_image.1 hr2 with ⟨j, _, rfl⟩
          split_ifs at hr1
          · exact Fin.succ_ne_zero j (Finset.mem_singleton.1 hr1)
          · exact Finset.notMem_empty _ hr1
      by_cases hperp : rowA N 0 ∉ perpSubspace K
      · simp only [hperp] at hacc
        set K' := K ⊓ LinearMap.ker (dotLin (rowA N 0))
        set u0 := (exists_affine_lift K x0 hperp (colC N 0)).choose
        have hu_spec := (exists_affine_lift K x0 hperp (colC N 0)).choose_spec
        have hK'_card : (pivotRows K').card + 1 = (pivotRows K).card := card_ker_hyperplane K hperp
        rcases ih K' (x0 + u0) (tailMat N) (by omega) hacc with
          ⟨hann', u', t, hut', huw', hu0', hugt', htw, hlu', hdep'⟩
        have hann : ∀ x ∈ K, (∀ i : Fin (k + 1), dotProduct (rowA N i) x = 0) → x = 0 :=
          fun x hx h0 => hann' x ⟨hx, h0 0⟩ fun i => h0 i.succ
        have h0in : (0 : Fin (k + 1)) ∈ relPivots K N := (mem_relPivots_zero_iff K N).2 hperp
        rw [hwm_shift (relPivots K N) (relPivots K' (tailMat N)) u' (mem_relPivots_succ_iff K N)] at hlu'
        refine ⟨hann, u' + 1, t, by omega, by omega, fun hm => absurd hm heq, fun _ => ⟨by omega, ?_, ?_⟩, htw, hlu', ?_⟩
        · rw [hcard_shift (relPivots K N) (relPivots K' (tailMat N)) u' (mem_relPivots_succ_iff K N)]
          simp only [h0in, ↓reduceIte]
          by_cases hK'm : (pivotRows K').card = m
          · have hu'0 : u' = 0 := hu0' hK'm; subst hu'0; simp; omega
          · have h2 := (hugt' (by omega)).2.1; omega
        · by_cases hK'm : (pivotRows K').card = m
          · have hu'0 : u' = 0 := hu0' hK'm; subst hu'0; exact h0in
          · have ⟨hu'1, _, hlast'⟩ := hugt' (by omega)
            have heq_f : (⟨u' + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨u' - 1, by omega⟩ : Fin k).succ :=
              Fin.ext (by simp; omega)
            rw [heq_f]; exact (mem_relPivots_succ_iff K N _).2 hlast'
        · have heq_f : (⟨u' + 1 + t, by omega⟩ : Fin (k + 1)) = (⟨u' + t, hut'⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [heq_f]; exact isRelDep_succ_of_not_perp K x0 N hu_spec.1 hu_spec.2 _ hdep'
      · simp only [hperp, ↓reduceDIte] at hacc
        by_cases hc0 : colC N 0 = dotProduct (rowA N 0) x0
        swap
        · simp only [hc0, ↓reduceIte] at hacc
        simp only [hc0, ↓reduceIte] at hacc
        have hin : rowA N 0 ∈ perpSubspace K := not_not.1 hperp
        have hK_eq : K ⊓ LinearMap.ker (dotLin (rowA N 0)) = K :=
          le_antisymm inf_le_left (le_inf (le_refl K) fun x hx => hin x hx)
        have hsh : ∀ i : Fin k, i.succ ∈ relPivots K N ↔ i ∈ relPivots K (tailMat N) := fun i => by
          rw [mem_relPivots_succ_iff, hK_eq]
        have h0out : (0 : Fin (k + 1)) ∉ relPivots K N := by rw [mem_relPivots_zero_iff]; exact hperp
        rcases ih K x0 (tailMat N) hKm hacc with
          ⟨hann', u', t, hut', huw', _, hugt', htw, hlu', hdep'⟩
        have ⟨hu'1, hcard', hlast'⟩ := hugt' hgt
        rw [hwm_shift (relPivots K N) (relPivots K (tailMat N)) u' hsh] at hlu'
        refine ⟨fun x hx h0 => hann' x hx fun i => h0 i.succ, u' + 1, t, by omega, by omega,
          fun hm => absurd hm heq, fun _ => ⟨by omega, ?_, ?_⟩, htw, hlu', ?_⟩
        · rw [hcard_shift (relPivots K N) (relPivots K (tailMat N)) u' hsh]
          simp only [h0out, ↓reduceIte, zero_add]; exact hcard'
        · have heq_f : (⟨u' + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨u' - 1, by omega⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [heq_f]; exact (hsh _).2 hlast'
        · have heq_f : (⟨u' + 1 + t, by omega⟩ : Fin (k + 1)) = (⟨u' + t, hut'⟩ : Fin k).succ :=
            Fin.ext (by simp; omega)
          rw [heq_f]; exact isRelDep_succ_of_perp K x0 N hin hc0 _ hdep'

/-- Top-level soundness: `PreAccept` for `s = 2` (`table26, 2, 6`) or `s ≥ 3` (`table410, min s 4, 10`)
implies `M ∈ FullColRank b (s + 1)` AND `MatchHit M`! -/
lemma preAccept_implies_fullRank_matchHit {b s : ℕ}
    (hs2 : 2 ≤ s) (M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2))
    (hacc : if s = 2 then PreAccept table26 2 6 b ⊤ 0 M else PreAccept table410 (min s 4) 10 b ⊤ 0 M) :
    Function.Injective M.mulVec ∧ MatchHit M := by
  classical
  have htop_piv := card_pivotRows_top s
  have hrel_eq_piv : relPivots (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2)) M =
      pivotRows (colSpan (initCols M) Finset.univ) := by
    ext r; simp only [relPivots, Finset.mem_filter, Finset.mem_univ, true_and, mem_pivotRows_iff, Submodule.mem_top]
    constructor
    · rintro ⟨x, hlt, hne⟩; exact ⟨(initCols M).mulVec x, (mem_colSpan_iff _ _ _).2 ⟨x, by simp, rfl⟩, hlt, hne⟩
    · rintro ⟨v, hv, hlt, hne⟩; rcases (mem_colSpan_iff _ _ _).1 hv with ⟨x, _, rfl⟩; exact ⟨x, hlt, hne⟩
  have finish : ∀ {m w : ℕ} {tbl : List (ℕ × ℕ)},
      (m = 2 ∧ w = 6 ∧ tbl = table26 ∧ s = 2) ∨ (m = min s 4 ∧ w = 10 ∧ tbl = table410 ∧ 3 ≤ s) →
      PreAccept tbl m w b ⊤ 0 M → Function.Injective M.mulVec ∧ MatchHit M := by
    intro m w tbl hcfg hpre
    have hKm : m ≤ (pivotRows (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2))).card := by
      rw [htop_piv]; rcases hcfg with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, h3⟩ <;> omega
    rcases preAccept_sound tbl m w b ⊤ 0 M hKm hpre with ⟨hann, u, t, hut, huw, hu0, hugt, htw, hlu, hdep⟩
    rw [hrel_eq_piv] at hugt hlu
    set PA := pivotRows (colSpan (initCols M) Finset.univ)
    set d : Fin b := ⟨u + t, hut⟩
    have hA_inj : Function.Injective (initCols M).mulVec := by
      intro x y hxy
      have h0 : (initCols M).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.1 (hann (x - y) Submodule.mem_top fun i => congrFun h0 i)
    have hPA_card : PA.card = s := by simpa [PA] using card_pivotRows_colSpan hA_inj Finset.univ
    have hc_not : lastCol M ∉ colSpan (initCols M) Finset.univ := by
      intro hmem; rcases (mem_colSpan_iff _ _ _).1 hmem with ⟨y, _, hy⟩
      have hne := hdep.2 y Submodule.mem_top fun r' _ => by rw [zero_add]; exact congrFun hy r'
      rw [zero_add] at hne; exact hne (congrFun hy d)
    have hM_inj : Function.Injective M.mulVec := by
      intro x y hxy
      have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hsplit : ∀ r : Fin b,
          (initCols M).mulVec (fun j => (x - y) j.castSucc) r + (x - y) (Fin.last s) * lastCol M r = 0 := fun r => by
        have hr := congrFun h0 r
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, initCols, lastCol, Matrix.of_apply,
          Pi.zero_apply] at hr ⊢
        rw [mul_comm ((x - y) (Fin.last s))]; exact hr
      have hlast0 : (x - y) (Fin.last s) = 0 := by
        by_contra hne
        have hone : (x - y) (Fin.last s) = 1 := zmod2_eq_one_of_ne_zero hne
        have heq : (initCols M).mulVec (fun j => (x - y) j.castSucc) = lastCol M := by
          funext r; have hr := hsplit r; rw [hone, one_mul] at hr; exact CharTwo.add_eq_zero.1 hr
        exact hc_not ((mem_colSpan_iff _ _ _).2 ⟨fun j => (x - y) j.castSucc, by simp, heq⟩)
      have hinit0 : (fun j : Fin s => (x - y) j.castSucc) = 0 := by
        apply hA_inj; rw [Matrix.mulVec_zero]; funext r
        have hr := hsplit r; rw [hlast0, zero_mul, add_zero] at hr; exact hr
      funext j; refine Fin.lastCases (sub_eq_zero.1 hlast0) (fun i => sub_eq_zero.1 (congrFun hinit0 i)) j
    have hd_in_M : d ∈ pivotRows (colSpan M Finset.univ) := by
      rcases hdep.1 with ⟨y, _, hylt⟩
      have hy_ne := hdep.2 y Submodule.mem_top hylt
      let v : Fin b → ZMod 2 := M.mulVec (Fin.snoc y 1)
      have hv_eval : ∀ r : Fin b, v r = dotProduct (rowA M r) y + colC M r := fun r => by
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, rowA, colC]
      refine (mem_pivotRows_iff _ d).2 ⟨v, (mem_colSpan_iff M Finset.univ v).2 ⟨_, by simp, rfl⟩, ?_, ?_⟩
      · intro r' hr'
        rw [hv_eval, show dotProduct (rowA M r') y = colC M r' by simpa using hylt r' hr']
        exact CharTwo.add_self_eq_zero _
      · rw [hv_eval]; intro h0; have heq := CharTwo.add_eq_zero.1 h0
        rw [zero_add] at hy_ne; exact hy_ne heq
    have hd_not_PA : d ∉ PA := by
      intro hdPA; rcases (mem_pivotRows_iff _ d).1 hdPA with ⟨v, hv, hvlt, hvne⟩
      rcases (mem_colSpan_iff _ _ _).1 hv with ⟨z, _, rfl⟩
      rcases hdep.1 with ⟨y, _, hylt⟩
      have h1 := hdep.2 y Submodule.mem_top hylt
      have h2 := hdep.2 (y + z) Submodule.mem_top fun r' hr' => by
        rw [zero_add, dotProduct_add, show dotProduct (rowA M r') z = 0 from hvlt r' hr', add_zero]
        simpa using hylt r' hr'
      rw [zero_add] at h1 h2; rw [dotProduct_add] at h2
      have hzd : dotProduct (rowA M d) z = 1 := zmod2_eq_one_of_ne_zero hvne
      rw [hzd] at h2
      rcases zmod2_cases (dotProduct (rowA M d) y) with ha | ha <;>
      rcases zmod2_cases (colC M d) with hb | hb <;> simp [ha, hb] at h1 h2
      exact absurd (by decide) h2
    have hPU : pivotRows (colSpan M Finset.univ) = insert d PA := by
      have hsub : insert d PA ⊆ pivotRows (colSpan M Finset.univ) := by
        rw [Finset.insert_subset_iff]
        refine ⟨hd_in_M, pivotRows_mono fun v hv => ?_⟩
        rcases (mem_colSpan_iff _ _ _).1 hv with ⟨x, _, rfl⟩
        refine (mem_colSpan_iff M Finset.univ _).2 ⟨Fin.snoc x 0, by simp, ?_⟩
        funext r; simp [Matrix.mulVec, dotProduct, initCols, Fin.sum_univ_castSucc]
      have hcard_ins : (insert d PA).card = s + 1 := by rw [Finset.card_insert_of_notMem hd_not_PA, hPA_card]
      have hcard_M : (pivotRows (colSpan M Finset.univ)).card = s + 1 := by
        simpa using card_pivotRows_colSpan hM_inj Finset.univ
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hmatch : matchPivot b PA = some d := by
      rcases hcfg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, h3⟩
      · have hu_eq : u = 0 := hu0 htop_piv; subst hu_eq
        unfold matchPivot; simp only [hPA_card, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hlu]
        simp [show t < b by omega, d]
      · unfold matchPivot
        simp only [hPA_card, show s ≠ 0 by omega, show s ≠ 1 by omega, show s ≠ 2 by omega, ↓reduceIte]
        have hws : winStart 4 PA = u := by
          unfold winStart; rw [hPA_card]
          by_cases hs3 : s ≤ 4
          · have he : (pivotRows (⊤ : Submodule (ZMod 2) (Fin s → ZMod 2))).card = min s 4 := by
              rw [htop_piv]; omega
            simp [hs3, hu0 he]
          · simp only [hs3, ↓reduceIte]
            have ⟨hu1, hfc, hlast⟩ := hugt (by rw [htop_piv]; omega)
            rw [htop_piv] at hfc
            have hidx_lt : s - 4 - 1 < (PA.sort (· ≤ ·)).length := by rw [sort_length, hPA_card]; omega
            have hlt_card : (PA.filter fun y : Fin b => y.val < u - 1).card = s - 4 - 1 := by
              have hsplit : PA.filter (fun y : Fin b => y.val < u) =
                  insert ⟨u - 1, by omega⟩ (PA.filter fun y : Fin b => y.val < u - 1) := by
                ext y; simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · intro ⟨hyP, hlt⟩
                  by_cases hy : y.val = u - 1
                  · left; exact Fin.ext hy
                  · right; exact ⟨hyP, by omega⟩
                · rintro (rfl | ⟨hyP, hlt⟩)
                  · exact ⟨hlast, by simp; omega⟩
                  · exact ⟨hyP, by omega⟩
              have hnot : (⟨u - 1, by omega⟩ : Fin b) ∉ PA.filter (fun y : Fin b => y.val < u - 1) := by simp
              rw [hsplit, Finset.card_insert_of_notMem hnot] at hfc; omega
            rcases List.mem_iff_getElem.1 ((mem_sort_iff PA _).2 hlast) with ⟨idx, hidx, heq_el⟩
            have hci := card_filter_lt_eq_index PA hidx
            rw [heq_el] at hci; dsimp only at hci
            have hidx_eq : idx = s - 4 - 1 := by omega
            have hnth : nthElem PA (s - 4 - 1) = u - 1 := by
              rw [← hidx_eq]; unfold nthElem; rw [List.getElem?_eq_getElem hidx, heq_el]
            rw [hnth]; omega
        rw [hws, hlu]; simp [hut, d]
    exact ⟨hM_inj, ⟨d, hmatch, hPU⟩⟩
  by_cases hs_eq2 : s = 2
  · simp only [hs_eq2, ↓reduceIte] at hacc; exact finish (Or.inl ⟨rfl, rfl, rfl, hs_eq2⟩) hacc
  · simp only [hs_eq2, ↓reduceIte] at hacc; exact finish (Or.inr ⟨rfl, rfl, rfl, by omega⟩) hacc

/-! ### Main Theorem: Pointwise One-Zero Acceptance Lower Bound (`η_opt1 = 313456390457 / 10^12`) -/

/-- Pointwise acceptance bound on `FullColRank b (s + 1)` for `b ≥ 144`, `1 ≤ s`, `2 * s ≤ b - 1`. -/
lemma matchHit_prob_ge_fullColRank {b s : ℕ} (hb : 144 ≤ b) (hs1 : 1 ≤ s) (hs_half : 2 * s ≤ b - 1) :
    letI := Classical.decPred (fun M : FullColRank b (s + 1) => MatchHit M.1)
    etaOpt1 * (Fintype.card (FullColRank b (s + 1)) : ℝ) ≤
      (Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} : ℝ) := by
  classical
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    have h1 := card_matchHit_one (b := b) (by omega)
    have h1r : (Fintype.card (FullColRank b 2) : ℝ) ≤
        3 * (Fintype.card {M : FullColRank b 2 // MatchHit M.1} : ℝ) := by exact_mod_cast h1
    have hconst : etaOpt1 ≤ 1 / 3 := by unfold etaOpt1; norm_num
    nlinarith
  · have hs2 : 2 ≤ s := by omega
    have htop_piv := card_pivotRows_top s
    have hcard_full_le : (Fintype.card (FullColRank b (s + 1)) : ℝ) ≤ (2 : ℝ) ^ (b * (s + 1)) := by
      have hle : Fintype.card (FullColRank b (s + 1)) ≤ Fintype.card (Matrix (Fin b) (Fin (s + 1)) (ZMod 2)) :=
        Fintype.card_subtype_le _
      have hmat : Fintype.card (Matrix (Fin b) (Fin (s + 1)) (ZMod 2)) = 2 ^ (b * (s + 1)) := by
        rw [← Fintype.card_congr Matrix.of]; simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
      rw [hmat] at hle; exact_mod_cast hle
    by_cases hs_eq2 : s = 2
    · subst hs_eq2
      have hrate_le : (windowRateQ table26 2 6 : ℝ) ≤ 1 / 2 := by rw [windowRateQ_26]; norm_num
      have hpre := card_preAccept (s := 2) table26 2 6 (by omega) (le_refl 2) hrate_le b (by omega) ⊤ 0 (by rw [htop_piv])
      rw [htop_piv] at hpre
      have hinj_card : Fintype.card {M : Matrix (Fin b) (Fin 3) (ZMod 2) // PreAccept table26 2 6 b ⊤ 0 M} ≤
          Fintype.card {M : FullColRank b 3 // MatchHit M.1} :=
        Fintype.card_le_of_injective
          (fun ⟨M, hM⟩ => let h := preAccept_implies_fullRank_matchHit (le_refl 2) M (by simpa using hM); ⟨⟨M, h.1⟩, h.2⟩)
          (fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (congrArg (fun x : {M : FullColRank b 3 // MatchHit M.1} => x.1.1) h))
      have hinj_r : (Fintype.card {M : Matrix (Fin b) (Fin 3) (ZMod 2) // PreAccept table26 2 6 b ⊤ 0 M} : ℝ) ≤
          (Fintype.card {M : FullColRank b 3 // MatchHit M.1} : ℝ) := by exact_mod_cast hinj_card
      have hnum : etaOpt1 ≤
          (windowRateQ table26 2 6 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (2 + 1)) / (1 - (2 : ℝ)⁻¹ ^ (2 + 1)) -
            (2 : ℝ) ^ 2 / (2 : ℝ) ^ (b - 6) := by
        rw [windowRateQ_26]
        have hdiv_le : (2 : ℝ) ^ 2 / (2 : ℝ) ^ (b - 6) ≤ (2 : ℝ) ^ 2 / (2 : ℝ) ^ 138 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        unfold etaOpt1
        have hnum0 : (313456390457 : ℝ) / 1000000000000 ≤
            (10199 : ℝ) / 28672 * (1 - (2 : ℝ)⁻¹ ^ (2 + 1)) / (1 - (2 : ℝ)⁻¹ ^ (2 + 1)) - (2 : ℝ) ^ 2 / (2 : ℝ) ^ 138 := by norm_num
        push_cast; linarith
      calc etaOpt1 * (Fintype.card (FullColRank b 3) : ℝ)
          ≤ etaOpt1 * (2 : ℝ) ^ (b * 3) := mul_le_mul_of_nonneg_left hcard_full_le (by unfold etaOpt1; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ _ := hpre
        _ ≤ _ := hinj_r
    · by_cases hex : s = 3
      · subst hex
        have hrate_le : (windowRateQ table410 3 10 : ℝ) ≤ 1 / 2 := by rw [windowRateQ_small]; norm_num
        have hpre := card_preAccept (s := 3) table410 3 10 (by omega) (le_refl 3) hrate_le b (by omega) ⊤ 0 (by rw [htop_piv])
        rw [htop_piv] at hpre
        have hinj_card : Fintype.card {M : Matrix (Fin b) (Fin 4) (ZMod 2) // PreAccept table410 3 10 b ⊤ 0 M} ≤
            Fintype.card {M : FullColRank b 4 // MatchHit M.1} :=
          Fintype.card_le_of_injective
            (fun ⟨M, hM⟩ => let h := preAccept_implies_fullRank_matchHit (by decide : 2 ≤ 3) M (by simpa using hM); ⟨⟨M, h.1⟩, h.2⟩)
            (fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (congrArg (fun x : {M : FullColRank b 4 // MatchHit M.1} => x.1.1) h))
        have hinj_r : (Fintype.card {M : Matrix (Fin b) (Fin 4) (ZMod 2) // PreAccept table410 3 10 b ⊤ 0 M} : ℝ) ≤
            (Fintype.card {M : FullColRank b 4 // MatchHit M.1} : ℝ) := by exact_mod_cast hinj_card
        have hnum : etaOpt1 ≤
            (windowRateQ table410 3 10 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (3 + 1)) / (1 - (2 : ℝ)⁻¹ ^ (3 + 1)) -
              (2 : ℝ) ^ 3 / (2 : ℝ) ^ (b - 10) := by
          rw [windowRateQ_small]
          have hdiv_le : (2 : ℝ) ^ 3 / (2 : ℝ) ^ (b - 10) ≤ (2 : ℝ) ^ 3 / (2 : ℝ) ^ 134 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          unfold etaOpt1
          have hnum0 : (313456390457 : ℝ) / 1000000000000 ≤
              (350401 : ℝ) / 1048576 * (1 - (2 : ℝ)⁻¹ ^ (3 + 1)) / (1 - (2 : ℝ)⁻¹ ^ (3 + 1)) - (2 : ℝ) ^ 3 / (2 : ℝ) ^ 134 := by norm_num
          push_cast; linarith
        calc etaOpt1 * (Fintype.card (FullColRank b 4) : ℝ)
            ≤ etaOpt1 * (2 : ℝ) ^ (b * 4) := mul_le_mul_of_nonneg_left hcard_full_le (by unfold etaOpt1; positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)
          _ ≤ _ := hpre
          _ ≤ _ := hinj_r
      have hs4 : 4 ≤ s := by omega
      have hrate_le : (windowRateQ table410 4 10 : ℝ) ≤ 1 / 2 := by rw [windowRateQ_410]; norm_num
      have hpre := card_preAccept (s := s) table410 4 10 (by omega) hs4 hrate_le b (by omega) ⊤ 0 (by rw [htop_piv]; exact hs4)
      rw [htop_piv] at hpre
      have hinj_card : Fintype.card {M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2) // PreAccept table410 4 10 b ⊤ 0 M} ≤
          Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} :=
        Fintype.card_le_of_injective
          (fun ⟨M, hM⟩ => let h := preAccept_implies_fullRank_matchHit hs2 M (by simpa [hs_eq2, Nat.min_eq_right hs4] using hM); ⟨⟨M, h.1⟩, h.2⟩)
          (fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (congrArg (fun x : {M : FullColRank b (s + 1) // MatchHit M.1} => x.1.1) h))
      have hinj_r : (Fintype.card {M : Matrix (Fin b) (Fin (s + 1)) (ZMod 2) // PreAccept table410 4 10 b ⊤ 0 M} : ℝ) ≤
          (Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} : ℝ) := by exact_mod_cast hinj_card
      have he410 : (windowRateQ table410 4 10 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (4 + 1)) = 344648946109 / 1099511627776 := by
        rw [windowRateQ_410]; push_cast; norm_num
      have hnum : etaOpt1 ≤
          (windowRateQ table410 4 10 : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (4 + 1)) / (1 - (2 : ℝ)⁻¹ ^ (s + 1)) -
            (2 : ℝ) ^ s / (2 : ℝ) ^ (b - 10) := by
        rw [he410]
        have hden_lt1 : 1 - (2 : ℝ)⁻¹ ^ (s + 1) ≤ 1 := by
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (s + 1) := by positivity
          linarith
        have hden_pos : (0 : ℝ) < 1 - (2 : ℝ)⁻¹ ^ (s + 1) := one_sub_half_pow_pos s
        have hphi_ge : (344648946109 : ℝ) / 1099511627776 ≤ (344648946109 : ℝ) / 1099511627776 / (1 - (2 : ℝ)⁻¹ ^ (s + 1)) := by
          rw [le_div_iff₀ hden_pos]
          calc (344648946109 : ℝ) / 1099511627776 * (1 - (2 : ℝ)⁻¹ ^ (s + 1))
              ≤ (344648946109 : ℝ) / 1099511627776 * 1 := mul_le_mul_of_nonneg_left hden_lt1 (by positivity)
            _ = _ := mul_one _
        have herr_le : (2 : ℝ) ^ s / (2 : ℝ) ^ (b - 10) ≤ 1 / (2 : ℝ) ^ 63 := by
          have hpow_eq : (2 : ℝ) ^ (b - 10) = (2 : ℝ) ^ s * (2 : ℝ) ^ (b - 10 - s) := by rw [← pow_add]; congr 1; omega
          rw [hpow_eq, div_mul_eq_div_div, div_self (by positivity : (2 : ℝ) ^ s ≠ 0)]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hconst : etaOpt1 ≤ (344648946109 : ℝ) / 1099511627776 - 1 / (2 : ℝ) ^ 63 := by unfold etaOpt1; norm_num
        linarith
      calc etaOpt1 * (Fintype.card (FullColRank b (s + 1)) : ℝ)
          ≤ etaOpt1 * (2 : ℝ) ^ (b * (s + 1)) := mul_le_mul_of_nonneg_left hcard_full_le (by unfold etaOpt1; positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ _ := hpre
        _ ≤ _ := hinj_r

/-- **Main One-Zero Acceptance Theorem (Lu Lemma 5.1(2))**:
For EVERY `b ≥ 144` and EVERY fixed one-zero word `w : Fin b → ZMod 3` (`(zeroSet w).card = 1`),
the fraction of `V ∈ BinGL b` accepting `w` is at least `etaOpt1 = 313456390457 / 10^12`! -/
theorem nodeColor_oneZero_prob_ge {b : ℕ} (hb : 144 ≤ b) {w : Fin b → ZMod 3}
    (hz1 : (zeroSet w).card = 1) :
    etaOpt1 * (Fintype.card (BinGL b) : ℝ) ≤
      (Fintype.card {V : BinGL b // (nodeColor b V w).isSome} : ℝ) := by
  classical
  rcases Finset.card_eq_one.1 hz1 with ⟨z0, hze⟩
  have hpart := card_partition_word w
  have hz0_not_pos : z0 ∉ posSet w :=
    Finset.disjoint_left.1 (zeroSet_disjoint_posSet w) (by rw [hze]; exact Finset.mem_singleton_self z0)
  have hz0_not_neg : z0 ∉ negSet w :=
    Finset.disjoint_left.1 (zeroSet_disjoint_negSet w) (by rw [hze]; exact Finset.mem_singleton_self z0)
  by_cases hend : (posSet w).card = 0 ∨ (posSet w).card = b - 1
  · have hall : ∀ V : BinGL b, (nodeColor b V w).isSome := fun V => by
      simp only [nodeColor_oneZero_eq V hze, hend, ↓reduceIte]; rfl
    have hcard : Fintype.card {V : BinGL b // (nodeColor b V w).isSome} = Fintype.card (BinGL b) :=
      Fintype.card_congr ⟨Subtype.val, fun V => ⟨V, hall V⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [hcard]
    have hle1 : etaOpt1 ≤ 1 := by unfold etaOpt1; norm_num
    calc etaOpt1 * (Fintype.card (BinGL b) : ℝ) ≤ 1 * (Fintype.card (BinGL b) : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
      _ = _ := one_mul _
  · have hpos_ge1 : 1 ≤ (posSet w).card := by omega
    have hneg_ge1 : 1 ≤ (negSet w).card := by omega
    have finish_oriented : ∀ (S : Finset (Fin b)) (hzS : z0 ∉ S) (h1 : 1 ≤ S.card) (hhalf : 2 * S.card ≤ b - 1),
        etaOpt1 * (Fintype.card (BinGL b) : ℝ) ≤
          (Fintype.card {V : BinGL b // (orientedEdgeColor V S z0).isSome} : ℝ) := by
      intro S hzS h1 hhalf
      set s := S.card
      have hs_le : s + 1 ≤ b := by omega
      have hmul := card_orientedEdge_mul_fullRank hs_le S rfl hzS
      have hmul_r : (Fintype.card {V : BinGL b // (orientedEdgeColor V S z0).isSome} : ℝ) *
          (fullRankCount b (s + 1) : ℝ) =
          (Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} : ℝ) *
            (fullRankCount b b : ℝ) := by exact_mod_cast hmul
      have hfr_pos : (0 : ℝ) < (fullRankCount b (s + 1) : ℝ) := by
        rw [← card_fullColRank]
        have hpos_nat : 0 < fullRankCount b (s + 1) := by
          unfold fullRankCount; refine Finset.prod_pos fun j _ => ?_
          have hlt : 2 ^ j.val < 2 ^ b := Nat.pow_lt_pow_right (by omega) (by omega); omega
        rw [card_fullColRank]; exact_mod_cast hpos_nat
      have hprob := matchHit_prob_ge_fullColRank hb h1 hhalf
      rw [card_fullColRank] at hprob; rw [card_binGL]
      have hstep : etaOpt1 * (fullRankCount b b : ℝ) * (fullRankCount b (s + 1) : ℝ) ≤
          (Fintype.card {V : BinGL b // (orientedEdgeColor V S z0).isSome} : ℝ) *
            (fullRankCount b (s + 1) : ℝ) := by
        rw [hmul_r]
        calc etaOpt1 * (fullRankCount b b : ℝ) * (fullRankCount b (s + 1) : ℝ)
            = (etaOpt1 * (fullRankCount b (s + 1) : ℝ)) * (fullRankCount b b : ℝ) := by ring
          _ ≤ (Fintype.card {M : FullColRank b (s + 1) // MatchHit M.1} : ℝ) * (fullRankCount b b : ℝ) :=
            mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_right hstep hfr_pos
    by_cases hdir : 2 * (posSet w).card ≤ b - 1
    · have heq : ∀ V : BinGL b, (nodeColor b V w).isSome ↔ (orientedEdgeColor V (posSet w) z0).isSome := fun V => by
        simp only [nodeColor_oneZero_eq V hze, hend, hdir, ↓reduceIte]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight heq)]
      exact finish_oriented (posSet w) hz0_not_pos hpos_ge1 hdir
    · have hhalf_neg : 2 * (negSet w).card ≤ b - 1 := by omega
      let eDual : {V : BinGL b // (nodeColor b V w).isSome} ≃
          {W : BinGL b // (orientedEdgeColor W (negSet w) z0).isSome} :=
        { toFun := fun ⟨V, hV⟩ => ⟨dualGL V, by
            simp only [nodeColor_oneZero_eq V hze, hend, hdir, ↓reduceIte] at hV; exact hV⟩
          invFun := fun ⟨W, hW⟩ => ⟨dualGL W, by
            simp only [nodeColor_oneZero_eq (dualGL W) hze, hend, hdir, ↓reduceIte, dualGL_involutive]; exact hW⟩
          left_inv := fun ⟨V, _⟩ => Subtype.ext (dualGL_involutive V)
          right_inv := fun ⟨W, _⟩ => Subtype.ext (dualGL_involutive W) }
      rw [Fintype.card_congr eDual]
      exact finish_oriented (negSet w) hz0_not_neg hneg_ge1 hhalf_neg

/-- **Sign-flipped one-zero acceptance bound**: for EVERY `b ≥ 144`, EVERY one-zero word `w`,
and EACH nonzero output color `c ∈ {1, 2}`, the fraction of `(V, ε) ∈ BinGL b × Bool` with
`signedNodeColor b V ε w = some c` is at least `etaOpt1 / 2`! -/
theorem signedNodeColor_oneZero_prob_ge {b : ℕ} (hb : 144 ≤ b) {w : Fin b → ZMod 3}
    (hz1 : (zeroSet w).card = 1) {c : ZMod 3} (hc : c ≠ 0) :
    (etaOpt1 / 2) * (Fintype.card (BinGL b × Bool) : ℝ) ≤
      (Fintype.card {p : BinGL b × Bool // signedNodeColor b p.1 p.2 w = some c} : ℝ) := by
  classical
  let e : {V : BinGL b // (nodeColor b V w).isSome} ≃
      {p : BinGL b × Bool // signedNodeColor b p.1 p.2 w = some c} :=
    { toFun := fun ⟨V, hV⟩ =>
        let c0 := (nodeColor b V w).get hV
        let ε := decide (c0 = c)
        ⟨(V, ε), by
          have hsome : nodeColor b V w = some c0 := (Option.some_get hV).symm
          have hc0_nz : c0 ≠ 0 := by
            rcases nodeColor_some_cases hsome with ⟨hze, _⟩ | ⟨_, hnz⟩
            · rw [hze] at hz1; simp at hz1
            · exact hnz
          unfold signedNodeColor; rw [hsome]; dsimp only [Option.map_some, ε]
          by_cases heq : c0 = c
          · simp [heq]
          · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1
            rcases zmod3_cases c0 with h0 | h1 | h2 <;> rcases zmod3_cases c with rfl | rfl | rfl <;>
            first | exact absurd h0 hc0_nz | exact absurd rfl hc | exact absurd h1 heq | exact absurd h2 heq |
              (rw [h1]; decide) | (rw [h2]; decide)⟩
      invFun := fun ⟨⟨V, ε⟩, h⟩ => ⟨V, by
        unfold signedNodeColor at h; cases hn : nodeColor b V w with
        | none => rw [hn] at h; cases h
        | some a => simp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨V, ε⟩, h⟩ => by
        apply Subtype.ext; refine Prod.ext rfl ?_
        unfold signedNodeColor at h; cases hn : nodeColor b V w with
        | none => rw [hn] at h; cases h
        | some a =>
          rw [hn] at h; dsimp only [Option.map_some] at h
          have ha_nz : a ≠ 0 := by
            rcases nodeColor_some_cases hn with ⟨hze, _⟩ | ⟨_, hnz⟩
            · rw [hze] at hz1; simp at hz1
            · exact hnz
          have heq_a : a = (nodeColor b V w).get (by simp [hn]) := by simp [hn]
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hneg : -a = c := Option.some.inj h
            have hne : a ≠ c := by rw [← hneg]; exact (zmod3_neg_of_ne_zero ha_nz).symm
            dsimp only; rw [← heq_a]; exact decide_eq_false hne
          · simp only [↓reduceIte] at h
            have hpos : a = c := Option.some.inj h
            dsimp only; rw [← heq_a]; exact decide_eq_true hpos }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
  push_cast
  have h1 := nodeColor_oneZero_prob_ge hb hz1
  linarith

/-- **Sign-flipped all-nonzero acceptance bound**: `signedNodeColor` fixes `0`, so the average
acceptance probability over `(BinGL b × Bool) × AllNonzero b` is still at least `bOpt1`. -/
theorem signedNodeColor_allNonzero_prob_ge {b : ℕ} (hb : 144 ≤ b) :
    bOpt1 * ((Fintype.card (BinGL b × Bool) : ℝ) * (2 : ℝ) ^ b) ≤
      (Fintype.card {p : (BinGL b × Bool) × AllNonzero b //
        signedNodeColor b p.1.1 p.1.2 p.2.1 = some 0} : ℝ) := by
  classical
  let e : {p : (BinGL b × Bool) × AllNonzero b // signedNodeColor b p.1.1 p.1.2 p.2.1 = some 0} ≃
      Bool × {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} :=
    { toFun := fun ⟨⟨⟨V, ε⟩, w⟩, h⟩ =>
        (ε, ⟨(V, w), by
          unfold signedNodeColor at h; cases hn : nodeColor b V w.1 with
          | none => rw [hn] at h; cases h
          | some a =>
            rw [hn] at h; dsimp only [Option.map_some] at h
            have ha : (if ε then a else -a) = 0 := Option.some.inj h
            cases ε <;> simp at ha <;> simp [ha]⟩)
      invFun := fun ⟨ε, ⟨⟨V, w⟩, h⟩⟩ => ⟨((V, ε), w), by unfold signedNodeColor; rw [h]; cases ε <;> simp⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  push_cast
  have h1 := nodeColor_allNonzero_prob_ge hb
  linarith

end

end C4aCapSet
