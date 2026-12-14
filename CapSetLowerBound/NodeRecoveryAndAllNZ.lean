module

public import CapSetLowerBound.TetradCount
public import Mathlib.Data.Nat.Choose.Bounds

public import CapSetLowerBound.NodeColorAndMixed

/-!
# Zero-Sum Recovery and All-Nonzero Acceptance Bound

Decomposes equal-sum zero-sum recovery (`nodeColor_recovery`, `signedNodeColor_recovery`)
into modular helper lemmas (no two all-nonzero, mixed-line, and cyclic one-zero
exclusions) and proves the all-nonzero acceptance probability bound `nodeColor_allNonzero_prob_ge`
(`B_opt1 = 320731 / 10^6`).
-/

@[expose] public section

namespace C4aCapSet

section

private lemma coordSum_third_eq {b : ℕ} {w1 w2 w3 : Fin b → ZMod 3}
    (hsum : w1 + w2 + w3 = 0) (hpi12 : coordSum w1 = coordSum w2) : coordSum w1 = coordSum w3 := by
  have htot : coordSum w1 + coordSum w2 + coordSum w3 = 0 := by
    unfold coordSum; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => congrFun hsum i
  rw [← hpi12] at htot
  have h21 : coordSum w1 + coordSum w1 + coordSum w1 = 0 := by
    have h30 : (3 : ZMod 3) = 0 := by decide
    calc coordSum w1 + coordSum w1 + coordSum w1 = (3 : ZMod 3) * coordSum w1 := by ring
      _ = 0 := by rw [h30, zero_mul]
  exact (eq_neg_of_add_eq_zero_right h21).trans (eq_neg_of_add_eq_zero_right htot).symm

private lemma recovery_no_two_allnz {b : ℕ} {u v w : Fin b → ZMod 3}
    (hu : zeroSet u = ∅) (hv : zeroSet v = ∅) (hw : (zeroSet w).card = 1)
    (huvw : u + v + w = 0) (hpuv : coordSum u = coordSum v) : False := by
  rcases Finset.card_eq_one.1 hw with ⟨z0, hzw⟩
  have hwz := apply_eq_zero_of_zeroSet_eq_singleton hzw
  have huz : u z0 ≠ 0 := fun h => by have : z0 ∈ zeroSet u := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩; rw [hu] at this; exact Finset.notMem_empty _ this
  have hvz : v z0 ≠ 0 := fun h => by have : z0 ∈ zeroSet v := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩; rw [hv] at this; exact Finset.notMem_empty _ this
  have hsum_z0 : u z0 + v z0 = 0 := by have := congrFun huvw z0; simp only [Pi.add_apply, Pi.zero_apply, hwz, add_zero] at this; exact this
  have hout : ∀ i, i ≠ z0 → u i = v i := fun i hne => by
    have hwi : w i ≠ 0 := fun h => hne (eq_of_zeroSet_eq_singleton hzw h)
    have hui : u i ≠ 0 := fun h => by have : i ∈ zeroSet u := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩; rw [hu] at this; exact Finset.notMem_empty _ this
    have hvi : v i ≠ 0 := fun h => by have : i ∈ zeroSet v := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩; rw [hv] at this; exact Finset.notMem_empty _ this
    exact (zmod3_add_eq_zero_of_ne_zero hui hvi hwi (congrFun huvw i)).1
  have hdiff : coordSum u - coordSum v = u z0 - v z0 := by
    unfold coordSum; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single z0]
    · intro i _ hne; exact sub_eq_zero.2 (hout i hne)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpuv, sub_self] at hdiff
  have heq : u z0 = v z0 := sub_eq_zero.1 hdiff.symm
  rcases zmod3_pair_sum_zero huz hvz hsum_z0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> · rw [h1, h2] at heq; exact absurd heq (by decide)

private lemma recovery_mixed_case {b : ℕ} (V : BinGL b) {w0 wa wb : Fin b → ZMod 3} {ca cb : ZMod 3}
    (h0 : nodeColor b V w0 = some 0) (ha : nodeColor b V wa = some ca) (hb : nodeColor b V wb = some cb)
    (hza : (zeroSet wa).card = 1) (hzb : (zeroSet wb).card = 1)
    (hline : w0 + wa + wb = 0) (hpi : coordSum w0 = coordSum wa) : ca + cb = 0 := by
  have ⟨hz0, hk_lo, hk_hi, hPX⟩ := (nodeColor_some_zero_iff V w0).1 h0
  rcases Finset.card_eq_one.1 hza with ⟨i, hzi⟩; rcases Finset.card_eq_one.1 hzb with ⟨j, hzj⟩
  have hwai := apply_eq_zero_of_zeroSet_eq_singleton hzi; have hwbj := apply_eq_zero_of_zeroSet_eq_singleton hzj
  have hw0_nz : ∀ r, w0 r ≠ 0 := fun r hr => by have : r ∈ zeroSet w0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩; rw [hz0] at this; exact Finset.notMem_empty _ this
  have hij : i ≠ j := by intro heq; subst heq; have := congrFun hline i; simp only [Pi.add_apply, Pi.zero_apply, hwai, hwbj, add_zero] at this; exact hw0_nz i this
  have hwaj : wa j = -w0 j := by have := congrFun hline j; simp only [Pi.add_apply, Pi.zero_apply, hwbj, add_zero] at this; exact eq_neg_of_add_eq_zero_right this
  have hwbi : wb i = -w0 i := by have := congrFun hline i; simp only [Pi.add_apply, Pi.zero_apply, hwai, add_zero] at this; exact eq_neg_of_add_eq_zero_right this
  have hout : ∀ r, r ≠ i → r ≠ j → wa r = w0 r ∧ wb r = w0 r := fun r hri hrj => by
    have ⟨e1, e2⟩ := zmod3_add_eq_zero_of_ne_zero (hw0_nz r) (fun h => hri (eq_of_zeroSet_eq_singleton hzi h))
      (fun h => hrj (eq_of_zeroSet_eq_singleton hzj h)) (congrFun hline r)
    exact ⟨e1.symm, e2.symm.trans e1.symm⟩
  have hsame_sign : w0 i = w0 j := by
    have hdiff : coordSum wa - coordSum w0 = (wa i - w0 i) + (wa j - w0 j) := by
      unfold coordSum; rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin b)))]
      · rw [Finset.sum_pair hij]
      · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact sub_eq_zero.2 (hout r hr.1 hr.2).1
    rw [← hpi, sub_self, hwai, hwaj] at hdiff
    have hlin : (0 : ZMod 3) = -w0 i + (-w0 j - w0 j) := by simpa using hdiff
    have h2j : -w0 j - w0 j = w0 j := by
      rcases zmod3_cases (w0 j) with h | h | h <;> simp [h] <;> decide
    rw [h2j] at hlin; exact (sub_eq_zero.1 (by linear_combination -hlin)).symm
  set X := posSet w0
  rw [nodeColor_oneZero_eq V hzi] at ha; rw [nodeColor_oneZero_eq V hzj] at hb
  rcases zmod3_cases (w0 i) with hwi0 | hwi1 | hwi2
  · exact absurd hwi0 (hw0_nz i)
  · have hiX : i ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hwi1⟩
    have hjX : j ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hsame_sign.symm.trans hwi1⟩
    have hpa : posSet wa = (X.erase i).erase j := by
      ext r; simp only [posSet, X, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hri : r = i; · subst hri; simp [hwai]
      by_cases hrj : r = j; · subst hrj; simp [hwaj, ← hsame_sign, hwi1]; decide
      simp [hri, hrj, (hout r hri hrj).1]
    have hpb : posSet wb = (X.erase i).erase j := by
      ext r; simp only [posSet, X, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hri : r = i; · subst hri; simp [hwbi, hwi1]; decide
      by_cases hrj : r = j; · subst hrj; simp [hwbj]
      simp [hri, hrj, (hout r hri hrj).2]
    have hcard_p : ((X.erase i).erase j).card = X.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hjX⟩), Finset.card_erase_of_mem hiX]; omega
    have hnot_end : ¬(((X.erase i).erase j).card = 0 ∨ ((X.erase i).erase j).card = b - 1) := by omega
    rw [hpa] at ha; rw [hpb] at hb; simp only [hnot_end, ↓reduceIte] at ha hb
    split_ifs at ha hb with hdir
    · exact (commonLower_colors_ne V hiX hjX hij hPX ha hb).2
    · have hiXc : i ∉ Xᶜ := by simpa using hiX
      have hjXc : j ∉ Xᶜ := by simpa using hjX
      have hna : negSet wa = insert j Xᶜ := by
        ext r; simp only [negSet, Finset.mem_insert, Finset.mem_compl, X, posSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hri : r = i; · subst hri; simp [hwai, hwi1, hij]; decide
        by_cases hrj : r = j; · subst hrj; rw [hwaj, ← hsame_sign, hwi1]; simp; decide
        rw [(hout r hri hrj).1]; rcases zmod3_cases (w0 r) with h0r | h1r | h2r
        · exact absurd h0r (hw0_nz r)
        · simp [h1r, hrj]; decide
        · simp [h2r, hrj]; decide
      have hnb : negSet wb = insert i Xᶜ := by
        ext r; simp only [negSet, Finset.mem_insert, Finset.mem_compl, X, posSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hri : r = i; · subst hri; rw [hwbi, hwi1]; simp; decide
        by_cases hrj : r = j; · subst hrj; simp [hwbj, ← hsame_sign, hwi1, hij.symm]; decide
        rw [(hout r hri hrj).2]; rcases zmod3_cases (w0 r) with h0r | h1r | h2r
        · exact absurd h0r (hw0_nz r)
        · simp [h1r, hri]; decide
        · simp [h2r, hri]; decide
      rw [hna] at ha; rw [hnb] at hb
      exact (commonUpper_colors_ne (dualGL V) hiXc hjXc hij (plane_dual V X hPX) ha hb).2
  · have hiX : i ∉ X := by simp [X, posSet, hwi2]; decide
    have hjX : j ∉ X := by simp [X, posSet, ← hsame_sign, hwi2]; decide
    have hpa : posSet wa = insert j X := by
      ext r; simp only [posSet, Finset.mem_insert, X, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hri : r = i; · subst hri; simp [hwai, hij, hwi2]; decide
      by_cases hrj : r = j; · subst hrj; rw [hwaj, ← hsame_sign, hwi2]; simp; decide
      simp [hrj, (hout r hri hrj).1]
    have hpb : posSet wb = insert i X := by
      ext r; simp only [posSet, Finset.mem_insert, X, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hri : r = i; · subst hri; rw [hwbi, hwi2]; simp; decide
      by_cases hrj : r = j; · subst hrj; simp [hwbj, hij.symm, ← hsame_sign, hwi2]; decide
      simp [hri, (hout r hri hrj).2]
    have hca : (posSet wa).card = X.card + 1 := by rw [hpa, Finset.card_insert_of_notMem hjX]
    have hcb : (posSet wb).card = X.card + 1 := by rw [hpb, Finset.card_insert_of_notMem hiX]
    have hna : ¬((posSet wa).card = 0 ∨ (posSet wa).card = b - 1) := by omega
    have hnb' : ¬((posSet wb).card = 0 ∨ (posSet wb).card = b - 1) := by omega
    simp only [hna, hnb', ↓reduceIte] at ha hb; rw [hca] at ha; rw [hcb] at hb
    split_ifs at ha hb with hdir
    · rw [hpa] at ha; rw [hpb] at hb; exact (commonUpper_colors_ne V hiX hjX hij hPX ha hb).2
    · have hiXc : i ∈ Xᶜ := by simpa using hiX
      have hjXc : j ∈ Xᶜ := by simpa using hjX
      have hna' : negSet wa = (Xᶜ.erase i).erase j := by
        ext r; simp only [negSet, Finset.mem_erase, Finset.mem_compl, X, posSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hri : r = i; · subst hri; simp [hwai]; decide
        by_cases hrj : r = j; · subst hrj; rw [hwaj, ← hsame_sign, hwi2]; simp; decide
        rw [(hout r hri hrj).1]; rcases zmod3_cases (w0 r) with h0r | h1r | h2r
        · exact absurd h0r (hw0_nz r)
        · simp [h1r, hri, hrj]; decide
        · simp [h2r, hri, hrj]; decide
      have hnb'' : negSet wb = (Xᶜ.erase i).erase j := by
        ext r; simp only [negSet, Finset.mem_erase, Finset.mem_compl, X, posSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hri : r = i; · subst hri; rw [hwbi, hwi2]; simp; decide
        by_cases hrj : r = j; · subst hrj; simp [hwbj]; decide
        rw [(hout r hri hrj).2]; rcases zmod3_cases (w0 r) with h0r | h1r | h2r
        · exact absurd h0r (hw0_nz r)
        · simp [h1r, hri, hrj]; decide
        · simp [h2r, hri, hrj]; decide
      rw [hna'] at ha; rw [hnb''] at hb
      exact (commonLower_colors_ne (dualGL V) hiXc hjXc hij (plane_dual V X hPX) ha hb).2

private lemma close_cyc_edge {b : ℕ} (M : BinGL b) (A : Finset (Fin b)) (x y z : Fin b)
    (hx : x ∉ A) (hy : y ∉ A) (hz : z ∉ A) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    {ca cb cc : ZMod 3} (ha : orientedEdgeColor M (insert y A) x = some ca)
    (hb : orientedEdgeColor M (insert z A) y = some cb)
    (hc : orientedEdgeColor M (insert x A) z = some cc) : False := by
  unfold orientedEdgeColor at ha hb hc
  cases hm1 : matchPivot b (pivotRows (colSpan M.1 (insert y A))) with
  | none => rw [hm1] at ha; cases ha
  | some d1 =>
    rw [hm1] at ha; dsimp only at ha; split_ifs at ha with hU1
    cases hm2 : matchPivot b (pivotRows (colSpan M.1 (insert z A))) with
    | none => rw [hm2] at hb; cases hb
    | some d2 =>
      rw [hm2] at hb; dsimp only at hb; split_ifs at hb with hU2
      cases hm3 : matchPivot b (pivotRows (colSpan M.1 (insert x A))) with
      | none => rw [hm3] at hc; cases hc
      | some d3 =>
        rw [hm3] at hc; dsimp only at hc; split_ifs at hc with hU3
        exact cyclic_edges_impossible M hx hy hz hxy hyz hzx hm1 hU1 hm2 hU2 hm3 hU3

private lemma recovery_cyc_one_orient {b : ℕ} (V : BinGL b) {w1 w2 w3 : Fin b → ZMod 3}
    {c1 c2 c3 : ZMod 3} {i j k : Fin b} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hz1 : zeroSet w1 = {i}) (hz2 : zeroSet w2 = {j}) (hz3 : zeroSet w3 = {k})
    (h1 : nodeColor b V w1 = some c1) (h2 : nodeColor b V w2 = some c2) (h3 : nodeColor b V w3 = some c3)
    (hout : ∀ r, r ≠ i → r ≠ j → r ≠ k → w1 r = w2 r ∧ w2 r = w3 r)
    (hc : w1 j = 1 ∧ w1 k = 2 ∧ w2 k = 1 ∧ w2 i = 2 ∧ w3 i = 1 ∧ w3 j = 2) : False := by
  have hw1i := apply_eq_zero_of_zeroSet_eq_singleton hz1
  have hw2j := apply_eq_zero_of_zeroSet_eq_singleton hz2
  have hw3k := apply_eq_zero_of_zeroSet_eq_singleton hz3
  rw [nodeColor_oneZero_eq V hz1] at h1; rw [nodeColor_oneZero_eq V hz2] at h2; rw [nodeColor_oneZero_eq V hz3] at h3
  set Apos := ((posSet w1).erase i).erase j |>.erase k
  set Aneg := ((negSet w1).erase i).erase j |>.erase k
  have hAp : i ∉ Apos ∧ j ∉ Apos ∧ k ∉ Apos := ⟨by simp [Apos], by simp [Apos], by simp [Apos]⟩
  have hAn : i ∉ Aneg ∧ j ∉ Aneg ∧ k ∉ Aneg := ⟨by simp [Aneg], by simp [Aneg], by simp [Aneg]⟩
  rcases hc with ⟨e1j, e1k, e2k, e2i, e3i, e3j⟩
  have hp1 : posSet w1 = insert j Apos := by
    ext r; simp only [posSet, Finset.mem_insert, Apos, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [hw1i, hij]
    by_cases hr2 : r = j; · subst hr2; simp [e1j]
    by_cases hr3 : r = k; · subst hr3; simp [e1k, hjk.symm]; decide
    simp [hr1, hr2, hr3]
  have hp2 : posSet w2 = insert k Apos := by
    ext r; simp only [posSet, Finset.mem_insert, Apos, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [e2i, hki.symm]; decide
    by_cases hr2 : r = j; · subst hr2; simp [hw2j, hjk]
    by_cases hr3 : r = k; · subst hr3; simp [e2k]
    simp [hr1, hr2, hr3, (hout r hr1 hr2 hr3).1]
  have hp3 : posSet w3 = insert i Apos := by
    ext r; simp only [posSet, Finset.mem_insert, Apos, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [e3i]
    by_cases hr2 : r = j; · subst hr2; simp [e3j, hij.symm]; decide
    by_cases hr3 : r = k; · subst hr3; simp [hw3k, hki]
    simp [hr1, hr2, hr3, (hout r hr1 hr2 hr3).1, (hout r hr1 hr2 hr3).2]
  have hn1 : negSet w1 = insert k Aneg := by
    ext r; simp only [negSet, Finset.mem_insert, Aneg, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [hw1i, hki.symm]; decide
    by_cases hr2 : r = j; · subst hr2; simp [e1j, hjk]; decide
    by_cases hr3 : r = k; · subst hr3; simp [e1k]
    simp [hr1, hr2, hr3]
  have hn2 : negSet w2 = insert i Aneg := by
    ext r; simp only [negSet, Finset.mem_insert, Aneg, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [e2i]
    by_cases hr2 : r = j; · subst hr2; simp [hw2j, hij.symm]; decide
    by_cases hr3 : r = k; · subst hr3; simp [e2k, hki]; decide
    simp [hr1, hr2, hr3, (hout r hr1 hr2 hr3).1]
  have hn3 : negSet w3 = insert j Aneg := by
    ext r; simp only [negSet, Finset.mem_insert, Aneg, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hr1 : r = i; · subst hr1; simp [e3i, hij]; decide
    by_cases hr2 : r = j; · subst hr2; simp [e3j]
    by_cases hr3 : r = k; · subst hr3; simp [hw3k, hjk.symm]; decide
    simp [hr1, hr2, hr3, (hout r hr1 hr2 hr3).1, (hout r hr1 hr2 hr3).2]
  have hpart := card_partition_word w1
  have hcz1 : (zeroSet w1).card = 1 := by rw [hz1, Finset.card_singleton]
  have hc_p1 : (posSet w1).card = Apos.card + 1 := by rw [hp1, Finset.card_insert_of_notMem hAp.2.1]
  have hc_p2 : (posSet w2).card = Apos.card + 1 := by rw [hp2, Finset.card_insert_of_notMem hAp.2.2]
  have hc_p3 : (posSet w3).card = Apos.card + 1 := by rw [hp3, Finset.card_insert_of_notMem hAp.1]
  have hc_n1 : (negSet w1).card = Aneg.card + 1 := by rw [hn1, Finset.card_insert_of_notMem hAn.2.2]
  have hne_end : ¬(Apos.card + 1 = 0 ∨ Apos.card + 1 = b - 1) := by omega
  rw [hc_p1] at h1; rw [hc_p2] at h2; rw [hc_p3] at h3; simp only [hne_end, ↓reduceIte] at h1 h2 h3
  split_ifs at h1 h2 h3 with hdir
  · rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3
    exact close_cyc_edge V Apos i j k hAp.1 hAp.2.1 hAp.2.2 hij hjk hki h1 h2 h3
  · rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3
    exact close_cyc_edge (dualGL V) Aneg i k j hAn.1 hAn.2.2 hAn.2.1 hki.symm hjk.symm hij.symm h1 h3 h2

private lemma recovery_three_onezero {b : ℕ} (V : BinGL b) {w1 w2 w3 : Fin b → ZMod 3}
    {c1 c2 c3 : ZMod 3} (h1 : nodeColor b V w1 = some c1) (h2 : nodeColor b V w2 = some c2)
    (h3 : nodeColor b V w3 = some c3) (hz1 : (zeroSet w1).card = 1) (hz2 : (zeroSet w2).card = 1)
    (hz3 : (zeroSet w3).card = 1) (hsum : w1 + w2 + w3 = 0)
    (hpi12 : coordSum w1 = coordSum w2) (hpi13 : coordSum w1 = coordSum w3) : w1 = w2 ∧ w2 = w3 := by
  rcases Finset.card_eq_one.1 hz1 with ⟨i, hzi⟩
  rcases Finset.card_eq_one.1 hz2 with ⟨j, hzj⟩
  rcases Finset.card_eq_one.1 hz3 with ⟨k, hzk⟩
  have hw1i := apply_eq_zero_of_zeroSet_eq_singleton hzi
  have hw2j := apply_eq_zero_of_zeroSet_eq_singleton hzj
  have hw3k := apply_eq_zero_of_zeroSet_eq_singleton hzk
  have h1nz : ∀ r, r ≠ i → w1 r ≠ 0 := fun r hr h0 => hr (eq_of_zeroSet_eq_singleton hzi h0)
  have h2nz : ∀ r, r ≠ j → w2 r ≠ 0 := fun r hr h0 => hr (eq_of_zeroSet_eq_singleton hzj h0)
  have h3nz : ∀ r, r ≠ k → w3 r ≠ 0 := fun r hr h0 => hr (eq_of_zeroSet_eq_singleton hzk h0)
  by_cases hsame : i = j ∨ j = k ∨ k = i
  · have hijk : i = j ∧ j = k := by
      rcases hsame with rfl | rfl | rfl
      · exact ⟨rfl, eq_of_zeroSet_eq_singleton hzk (by have := congrFun hsum i; simp only [Pi.add_apply, Pi.zero_apply, hw1i, hw2j, zero_add] at this; exact this)⟩
      · exact ⟨(eq_of_zeroSet_eq_singleton hzi (by have := congrFun hsum j; simp only [Pi.add_apply, Pi.zero_apply, hw2j, hw3k, add_zero] at this; exact this)).symm, rfl⟩
      · have hk2 := eq_of_zeroSet_eq_singleton hzj (by have := congrFun hsum k; simp only [Pi.add_apply, Pi.zero_apply, hw1i, hw3k, zero_add, add_zero] at this; exact this)
        exact ⟨hk2, hk2.symm⟩
    rcases hijk with ⟨rfl, rfl⟩
    have hall : ∀ r, w1 r = w2 r ∧ w2 r = w3 r := fun r => by
      by_cases hr : r = i
      · subst hr; exact ⟨hw1i.trans hw2j.symm, hw2j.trans hw3k.symm⟩
      · exact zmod3_add_eq_zero_of_ne_zero (h1nz r hr) (h2nz r hr) (h3nz r hr) (congrFun hsum r)
    exact ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
  · push Not at hsame; rcases hsame with ⟨hij, hjk, hki⟩; exfalso
    have hout : ∀ r, r ≠ i → r ≠ j → r ≠ k → w1 r = w2 r ∧ w2 r = w3 r := fun r hri hrj hrk =>
      zmod3_add_eq_zero_of_ne_zero (h1nz r hri) (h2nz r hrj) (h3nz r hrk) (congrFun hsum r)
    have hsi : w2 i + w3 i = 0 := by have := congrFun hsum i; simp only [Pi.add_apply, Pi.zero_apply, hw1i, zero_add] at this; exact this
    have hsj : w1 j + w3 j = 0 := by have := congrFun hsum j; simp only [Pi.add_apply, Pi.zero_apply, hw2j, add_zero] at this; exact this
    have hsk : w1 k + w2 k = 0 := by have := congrFun hsum k; simp only [Pi.add_apply, Pi.zero_apply, hw3k, add_zero] at this; exact this
    have hsum_loc : ∀ (u v : Fin b → ZMod 3), (∀ r, r ≠ i → r ≠ j → r ≠ k → u r = v r) →
        coordSum u = coordSum v → u i + u j + u k = v i + v j + v k := fun u v huv hpi_uv => by
      have hdiff : coordSum u - coordSum v = (u i - v i) + (u j - v j) + (u k - v k) := by
        unfold coordSum; rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin b)))]
        · rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hjk]; ring
        · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact sub_eq_zero.2 (huv r hr.1 hr.2.1 hr.2.2)
      rw [hpi_uv, sub_self] at hdiff; linear_combination -hdiff
    have hl12 := hsum_loc w1 w2 (fun r h1 h2 h3 => (hout r h1 h2 h3).1) hpi12
    have hl13 := hsum_loc w1 w3 (fun r h1 h2 h3 => (hout r h1 h2 h3).1.trans (hout r h1 h2 h3).2) hpi13
    have hcyc : (w1 j = 1 ∧ w1 k = 2 ∧ w2 k = 1 ∧ w2 i = 2 ∧ w3 i = 1 ∧ w3 j = 2) ∨
        (w1 j = 2 ∧ w1 k = 1 ∧ w2 k = 2 ∧ w2 i = 1 ∧ w3 i = 2 ∧ w3 j = 1) := by
      rcases zmod3_pair_sum_zero (h2nz i hij) (h3nz i hki.symm) hsi with ⟨hi2, hi3⟩ | ⟨hi2, hi3⟩ <;>
      rcases zmod3_pair_sum_zero (h1nz j hij.symm) (h3nz j hjk) hsj with ⟨hj1, hj3⟩ | ⟨hj1, hj3⟩ <;>
      rcases zmod3_pair_sum_zero (h1nz k hki) (h2nz k hjk.symm) hsk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      simp [hw1i, hw2j, hw3k, hi2, hi3, hj1, hj3, hk1, hk2] at hl12 hl13 ⊢ <;> exact absurd hl12 (by decide)
    rcases hcyc with hc | hc
    · exact recovery_cyc_one_orient V hij hjk hki hzi hzj hzk h1 h2 h3 hout hc
    · exact recovery_cyc_one_orient V hki.symm hjk.symm hij.symm hzi hzk hzj h1 h3 h2
        (fun r hri hrk hrj => let t := hout r hri hrj hrk; ⟨t.1.trans t.2, t.2.symm⟩)
        ⟨hc.2.1, hc.1, hc.2.2.2.2.2, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.1⟩

theorem nodeColor_recovery {b : ℕ} (_hb : 7 ≤ b) (V : BinGL b) {w1 w2 w3 : Fin b → ZMod 3} {c1 c2 c3 : ZMod 3}
    (h1 : nodeColor b V w1 = some c1) (h2 : nodeColor b V w2 = some c2) (h3 : nodeColor b V w3 = some c3)
    (hsum : w1 + w2 + w3 = 0) (hpi12 : coordSum w1 = coordSum w2) :
    c1 + c2 + c3 = 0 ∧ (c1 = c2 → c2 = c3 → w1 = w2 ∧ w2 = w3) := by
  classical
  have hpi13 := coordSum_third_eq hsum hpi12
  rcases nodeColor_some_cases h1 with ⟨hz1, rfl⟩ | ⟨hz1, hc1nz⟩ <;>
  rcases nodeColor_some_cases h2 with ⟨hz2, rfl⟩ | ⟨hz2, hc2nz⟩ <;>
  rcases nodeColor_some_cases h3 with ⟨hz3, rfl⟩ | ⟨hz3, hc3nz⟩
  · refine ⟨by simp, fun _ _ => ?_⟩
    have hall : ∀ r, w1 r = w2 r ∧ w2 r = w3 r := fun r =>
      zmod3_add_eq_zero_of_ne_zero
        (fun h => Finset.notMem_empty r (hz1 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        (fun h => Finset.notMem_empty r (hz2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        (fun h => Finset.notMem_empty r (hz3 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (congrFun hsum r)
    exact ⟨funext fun r => (hall r).1, funext fun r => (hall r).2⟩
  · exact absurd (recovery_no_two_allnz hz1 hz2 hz3 hsum hpi12) id
  · exact absurd (recovery_no_two_allnz hz1 hz3 hz2 (by linear_combination hsum) hpi13) id
  · exact ⟨by rw [zero_add, recovery_mixed_case V h1 h2 h3 hz2 hz3 hsum hpi12], fun h02 _ => absurd h02.symm hc2nz⟩
  · exact absurd (recovery_no_two_allnz hz2 hz3 hz1 (by linear_combination hsum) (hpi12.symm.trans hpi13)) id
  · exact ⟨by rw [add_zero, recovery_mixed_case V h2 h1 h3 hz1 hz3 (by linear_combination hsum) hpi12.symm], fun h10 _ => absurd h10 hc1nz⟩
  · exact ⟨by rw [recovery_mixed_case V h3 h1 h2 hz1 hz2 (by linear_combination hsum) hpi13.symm, add_zero], fun _ h20 => absurd h20 hc2nz⟩
  · rcases recovery_three_onezero V h1 h2 h3 hz1 hz2 hz3 hsum hpi12 hpi13 with ⟨rfl, rfl⟩
    rw [h1] at h2 h3; cases h2; cases h3
    refine ⟨?_, fun _ _ => ⟨rfl, rfl⟩⟩
    rcases zmod3_cases c1 with h | h | h <;> simp [h] <;> decide

theorem signedNodeColor_recovery {b : ℕ} (hb : 7 ≤ b) (V : BinGL b) (ε : Bool)
    {w1 w2 w3 : Fin b → ZMod 3} {c1 c2 c3 : ZMod 3}
    (h1 : signedNodeColor b V ε w1 = some c1) (h2 : signedNodeColor b V ε w2 = some c2)
    (h3 : signedNodeColor b V ε w3 = some c3) (hsum : w1 + w2 + w3 = 0) (hpi12 : coordSum w1 = coordSum w2) :
    c1 + c2 + c3 = 0 ∧ (c1 = c2 → c2 = c3 → w1 = w2 ∧ w2 = w3) := by
  unfold signedNodeColor at h1 h2 h3
  cases hn1 : nodeColor b V w1 with
  | none => rw [hn1] at h1; cases h1
  | some a1 => cases hn2 : nodeColor b V w2 with
    | none => rw [hn2] at h2; cases h2
    | some a2 => cases hn3 : nodeColor b V w3 with
      | none => rw [hn3] at h3; cases h3
      | some a3 =>
        rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3; cases h1; cases h2; cases h3
        have ⟨hs, he⟩ := nodeColor_recovery hb V hn1 hn2 hn3 hsum hpi12
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [← neg_add, ← neg_add, hs, neg_zero], fun e1 e2 => he (neg_injective e1) (neg_injective e2)⟩
        · simp only [↓reduceIte]; exact ⟨hs, he⟩

noncomputable def bOpt1 : ℝ := 320731 / 1000000

def allNonzeroEquivFinset (b : ℕ) : AllNonzero b ≃ Finset (Fin b) where
  toFun w := posSet w.1
  invFun X := ⟨fun i => if i ∈ X then 1 else 2, fun i => by dsimp only; split_ifs <;> decide⟩
  left_inv w := Subtype.ext (funext fun i => by
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod3_cases (w.1 i) with h | h | h
    · exact absurd h (w.2 i)
    · simp [h]
    · simp [h]; intro h21; exact absurd h21 (by decide))
  right_inv X := by
    ext i; dsimp only [posSet]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hi
    · simp [hi]
    · simp [hi]; decide

lemma card_allNonzero (b : ℕ) : Fintype.card (AllNonzero b) = 2 ^ b := by
  rw [Fintype.card_congr (allNonzeroEquivFinset b), Fintype.card_finset, Fintype.card_fin]

lemma two_pow_ge_cubic_scaled : ∀ n : ℕ, 60 ≤ n → 2 * (1 + n + n * n + n ^ 3) * 100000000 ≤ 2 ^ n := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.pow_succ 2 k]
    have hstep : 2 * (1 + (k + 1) + (k + 1) * (k + 1) + (k + 1) ^ 3) ≤ 2 * (2 * (1 + k + k * k + k ^ 3)) := by nlinarith
    nlinarith

lemma card_bad_layers_le (b : ℕ) :
    (Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card ≤ 2 * (1 + b + b * b + b ^ 3) := by
  classical
  have hsub : (Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)) ⊆
      (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4) ∪
      (Finset.univ.filter fun X : Finset (Fin b) => b < X.card + 4) := fun X hX => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hX ⊢; omega
  have hle_four : (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4).card ≤ 1 + b + b * b + b ^ 3 := by
    have hsub3 : (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4) ⊆
        Finset.powersetCard 0 Finset.univ ∪ (Finset.powersetCard 1 Finset.univ ∪ (Finset.powersetCard 2 Finset.univ ∪ Finset.powersetCard 3 Finset.univ)) := by
      intro X hX; have hc := (Finset.mem_filter.1 hX).2
      simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and]; omega
    calc (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4).card
        ≤ (Finset.powersetCard 0 (Finset.univ : Finset (Fin b))).card +
          ((Finset.powersetCard 1 (Finset.univ : Finset (Fin b))).card +
           ((Finset.powersetCard 2 (Finset.univ : Finset (Fin b))).card +
            (Finset.powersetCard 3 (Finset.univ : Finset (Fin b))).card)) :=
            le_trans (Finset.card_le_card hsub3) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
      _ = b.choose 0 + (b.choose 1 + (b.choose 2 + b.choose 3)) := by simp [Finset.card_powersetCard, Fintype.card_fin]
      _ ≤ 1 + b + b * b + b ^ 3 := by
            have hc3 := Nat.choose_le_pow b 3
            rw [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
            have : b * (b - 1) / 2 ≤ b * b := le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left b (Nat.sub_le b 1))
            omega
  have hcomp_eq : (Finset.univ.filter fun X : Finset (Fin b) => b < X.card + 4).card ≤
      (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4).card :=
    Finset.card_le_card_of_injOn (fun X => Xᶜ)
      (fun X hX => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; have := X.card_add_card_compl; simp only [Fintype.card_fin] at this; omega)
      (fun _ _ _ _ h => compl_injective h)
  calc (Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card
      ≤ (Finset.univ.filter fun X : Finset (Fin b) => X.card < 4).card +
        (Finset.univ.filter fun X : Finset (Fin b) => b < X.card + 4).card := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    _ ≤ (1 + b + b * b + b ^ 3) + (1 + b + b * b + b ^ 3) := Nat.add_le_add hle_four (le_trans hcomp_eq hle_four)
    _ = 2 * (1 + b + b * b + b ^ 3) := by ring

theorem nodeColor_allNonzero_prob_ge {b : ℕ} (hb : 144 ≤ b) :
    bOpt1 * ((Fintype.card (BinGL b) : ℝ) * (2 : ℝ) ^ b) ≤
      (Fintype.card {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} : ℝ) := by
  classical
  let GoodX := Finset.univ.filter fun X : Finset (Fin b) => 4 ≤ X.card ∧ X.card + 4 ≤ b
  have hsum_eq : (Fintype.card {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} : ℕ) =
      ∑ X ∈ GoodX, Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} := by
    have h1 : Fintype.card {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} =
        ∑ w : AllNonzero b, Fintype.card {V : BinGL b // nodeColor b V w.1 = some 0} := by
      let e : {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} ≃
          Σ w : AllNonzero b, {V : BinGL b // nodeColor b V w.1 = some 0} :=
        { toFun := fun ⟨⟨V, w⟩, h⟩ => ⟨w, ⟨V, h⟩⟩, invFun := fun ⟨w, ⟨V, h⟩⟩ => ⟨⟨V, w⟩, h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
    rw [h1, ← Equiv.sum_comp (allNonzeroEquivFinset b).symm,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X : Finset (Fin b) => 4 ≤ X.card ∧ X.card + 4 ≤ b)]
    have hzero_bad : ∑ X ∈ Finset.univ.filter (fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)),
        Fintype.card {V : BinGL b // nodeColor b V ((allNonzeroEquivFinset b).symm X).1 = some 0} = 0 :=
      Finset.sum_eq_zero fun X hX => by
        have hbad : ¬(4 ≤ X.card ∧ X.card + 4 ≤ b) := (Finset.mem_filter.1 hX).2
        have hpos : posSet ((allNonzeroEquivFinset b).symm X).1 = X := (allNonzeroEquivFinset b).apply_symm_apply X
        have hemp : IsEmpty {V : BinGL b // nodeColor b V ((allNonzeroEquivFinset b).symm X).1 = some 0} :=
          ⟨fun ⟨V, hV⟩ => by have ⟨_, hl, hr, _⟩ := (nodeColor_some_zero_iff V _).1 hV; rw [hpos] at hl hr; exact hbad ⟨hl, hr⟩⟩
        exact @Fintype.card_eq_zero _ _ hemp
    rw [hzero_bad, add_zero]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hgood := (Finset.mem_filter.1 hX).2
    have hpos : posSet ((allNonzeroEquivFinset b).symm X).1 = X := (allNonzeroEquivFinset b).apply_symm_apply X
    have hze : zeroSet ((allNonzeroEquivFinset b).symm X).1 = ∅ := by
      ext i; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact ((allNonzeroEquivFinset b).symm X).2 i
    exact Fintype.card_congr
      { toFun := fun ⟨V, hV⟩ => ⟨V, by have ⟨_, _, _, hp⟩ := (nodeColor_some_zero_iff V _).1 hV; rwa [hpos] at hp⟩
        invFun := fun ⟨V, hV⟩ => ⟨V, (nodeColor_some_zero_iff V _).2
          ⟨hze, by rw [hpos]; exact hgood.1, by rw [hpos]; exact hgood.2, by rw [hpos]; exact hV⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_eq' : (Fintype.card {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} : ℝ) =
      ∑ X ∈ GoodX, (Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} : ℝ) := by
    rw [← Nat.cast_sum]; exact congrArg (Nat.cast : ℕ → ℝ) hsum_eq
  rw [hsum_eq']
  have hsum_ge : (GoodX.card : ℝ) * ((32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ)) ≤
      ∑ X ∈ GoodX, (Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} : ℝ) := by
    calc (GoodX.card : ℝ) * ((32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ))
        = ∑ _X ∈ GoodX, ((32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun X hx => by
        have hX := (Finset.mem_filter.mp hx).2
        exact profile_prob_ge X hX.1 hX.2
  have hcard_good : (2 : ℝ) ^ b * (1 - (1 : ℝ) / 100000000) ≤ (GoodX.card : ℝ) := by
    have htot : GoodX.card + (Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card = 2 ^ b := by
      simpa [GoodX, Fintype.card_finset, Fintype.card_fin] using Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Finset (Fin b)))) (p := fun X : Finset (Fin b) => 4 ≤ X.card ∧ X.card + 4 ≤ b) (f := fun _ => (1 : ℕ))
    have hbad_real : ((Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card : ℝ) ≤
        (2 : ℝ) ^ b / 100000000 := by
      have hcast : ((Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card : ℝ) * 100000000 ≤ (2 : ℝ) ^ b := by
        exact_mod_cast le_trans (Nat.mul_le_mul_right 100000000 (card_bad_layers_le b)) (two_pow_ge_cubic_scaled b (by omega))
      linarith
    have htot_real : (GoodX.card : ℝ) + ((Finset.univ.filter fun X : Finset (Fin b) => ¬(4 ≤ X.card ∧ X.card + 4 ≤ b)).card : ℝ) = (2 : ℝ) ^ b := by
      exact_mod_cast htot
    linarith
  have hconst : bOpt1 ≤ (1 - (1 : ℝ) / 100000000) * ((32073121 : ℝ) / 100000000) := by unfold bOpt1; norm_num
  calc bOpt1 * ((Fintype.card (BinGL b) : ℝ) * (2 : ℝ) ^ b)
      ≤ ((1 - (1 : ℝ) / 100000000) * ((32073121 : ℝ) / 100000000)) * ((Fintype.card (BinGL b) : ℝ) * (2 : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_right hconst (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    _ = ((2 : ℝ) ^ b * (1 - (1 : ℝ) / 100000000)) * ((32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ)) := by ring
    _ ≤ (GoodX.card : ℝ) * ((32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_good (by positivity)
    _ ≤ _ := hsum_ge

end

end C4aCapSet
