module
public import FlagGoal
/- Cyclic edge reduction. The two orientation arguments are adapted from
   NodeRecoveryAndAllNZ.lean (see NOTICE.md for provenance). -/
@[expose] public section
namespace C4aCapSet.Flag
open Filter Topology
set_option maxHeartbeats 2000000
abbrev Rule (b : ℕ) := Finset (Fin b) → Fin b → Prop

def NoCycle {b : ℕ} (E : Rule b) : Prop :=
  ∀ (A : Finset (Fin b)) (i j k : Fin b), i ∉ A → j ∉ A → k ∉ A →
    i ≠ j → j ≠ k → k ≠ i →
    E (insert j A) i → E (insert k A) j → E (insert i A) k → False

def orient {b : ℕ} (w : Fin b → ZMod 3) : Finset (Fin b) :=
  if b-1 ≤ 2 * (posSet w).card then posSet w else negSet w

def Use {b : ℕ} (E : Rule b) (w : Fin b → ZMod 3) : Prop :=
  ∀ i : Fin b, zeroSet w = {i} → E (orient w) i

private lemma cyclic_orient {b : ℕ} {E : Rule b} (avoid : NoCycle E)
    {w1 w2 w3 : Fin b → ZMod 3}
    {i j k : Fin b} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hz1 : zeroSet w1 = {i}) (hz2 : zeroSet w2 = {j}) (hz3 : zeroSet w3 = {k})
    (u1 : Use E w1) (u2 : Use E w2) (u3 : Use E w3)
    (hout : ∀ r, r ≠ i → r ≠ j → r ≠ k → w1 r = w2 r ∧ w2 r = w3 r)
    (hc : w1 j = 1 ∧ w1 k = 2 ∧ w2 k = 1 ∧ w2 i = 2 ∧ w3 i = 1 ∧ w3 j = 2) : False := by
  have hw1i := apply_eq_zero_of_zeroSet_eq_singleton hz1
  have hw2j := apply_eq_zero_of_zeroSet_eq_singleton hz2
  have hw3k := apply_eq_zero_of_zeroSet_eq_singleton hz3
  have h1 := u1 i hz1
  have h2 := u2 j hz2
  have h3 := u3 k hz3
  unfold orient at h1 h2 h3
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
  have hc_p1 : (posSet w1).card = Apos.card + 1 := by rw [hp1, Finset.card_insert_of_notMem hAp.2.1]
  have hc_p2 : (posSet w2).card = Apos.card + 1 := by rw [hp2, Finset.card_insert_of_notMem hAp.2.2]
  have hc_p3 : (posSet w3).card = Apos.card + 1 := by rw [hp3, Finset.card_insert_of_notMem hAp.1]
  rw [hc_p1] at h1; rw [hc_p2] at h2; rw [hc_p3] at h3
  split_ifs at h1 h2 h3 with hdir
  · rw [hp1] at h1; rw [hp2] at h2; rw [hp3] at h3
    exact avoid Apos i j k hAp.1 hAp.2.1 hAp.2.2 hij hjk hki h1 h2 h3
  · rw [hn1] at h1; rw [hn2] at h2; rw [hn3] at h3
    exact avoid Aneg i k j hAn.1 hAn.2.2 hAn.2.1 hki.symm hjk.symm hij.symm h1 h3 h2

theorem safe_of_edges {b : ℕ} {E : Rule b} (avoid : NoCycle E)
    {w1 w2 w3 : Fin b → ZMod 3}
    (h1 : Use E w1) (h2 : Use E w2) (h3 : Use E w3)
    (hz1 : (zeroSet w1).card = 1) (hz2 : (zeroSet w2).card = 1)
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
    · exact cyclic_orient avoid hij hjk hki hzi hzj hzk h1 h2 h3 hout hc
    · exact cyclic_orient avoid hki.symm hjk.symm hij.symm hzi hzk hzj h1 h3 h2
        (fun r hri hrk hrj => let t := hout r hri hrj hrk; ⟨t.1.trans t.2, t.2.symm⟩)
        ⟨hc.2.1, hc.1, hc.2.2.2.2.2, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.1⟩

def One (b : ℕ) : Finset (Fin b → ZMod 3) :=
  (Finset.univ : Finset (Fin b)).biUnion fun i =>
    Finset.univ.filter fun w => w i = 0 ∧ ∀ j, j ≠ i → w j ≠ 0

theorem one_iff {b : ℕ} {w : Fin b → ZMod 3} :
    w ∈ One b ↔ (zeroSet w).card = 1 := by
  rw [One, Finset.mem_biUnion, Finset.card_eq_one]
  constructor
  · rintro ⟨i,_,hi⟩
    obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨i,?_⟩
    ext j
    simp only [zeroSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => Classical.byContradiction fun ne => hj j ne h,fun h => by rw [h];exact hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      apply_eq_zero_of_zeroSet_eq_singleton hi,fun j hj h => hj (eq_of_zeroSet_eq_singleton hi h)⟩⟩

theorem oriented_majority {b : ℕ} (hb : 7 ≤ b) {w : Fin b → ZMod 3}
    {i : Fin b} (hi : zeroSet w = {i}) : 3 ≤ (orient w).card ∧ i ∉ orient w := by
  have hh := card_partition_word w
  rw [hi, Finset.card_singleton] at hh
  have hw := apply_eq_zero_of_zeroSet_eq_singleton hi
  unfold orient
  split <;> refine ⟨by omega,?_⟩ <;> simp [posSet,negSet,hw] ; decide

open scoped Classical in
def LocalCertificate (b : ℕ) : Prop :=
  ∃ (Ω : Type) (_inst : Fintype Ω) (E : Ω → Rule b),
    0 < Fintype.card Ω ∧ (∀ u, NoCycle (E u)) ∧
    ∀ (S : Finset (Fin b)) (i : Fin b), 3 ≤ S.card → i ∉ S →
      10661655 * Fintype.card Ω ≤ 33554432 * (Finset.univ.filter fun u => E u S i).card

theorem of_local {b : ℕ} (hb : 7 ≤ b) (hcert : LocalCertificate b) : HasBlock b := by
  classical
  obtain ⟨Ω,inst,E,hpos,avoid,mass⟩ := hcert
  intro x hx
  let W (u : Ω) := (One b).filter (Use (E u))
  have hs : ∀ u, SameSumSafe (W u) := by
    intro u a ha c hc d hd hz eq1 eq2
    simp only [W,Finset.mem_filter] at ha hc hd
    exact safe_of_edges (avoid u) ha.2 hc.2 hd.2 (one_iff.mp ha.1) (one_iff.mp hc.1)
      (one_iff.mp hd.1) hz eq1 (eq1.trans eq2)
  have ht : ∑ w ∈ One b, wtWord (fun _ => x) w = b*x := by
    simpa [One] using (sum_wtWord_oneZero_eq (fun _ : Fin b => x)).2
  have hu : ∀ w ∈ One b, eta * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun u => Use (E u) w).card : ℝ) := by
    intro w hw
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (one_iff.mp hw)
    obtain ⟨he,hn⟩ := oriented_majority hb hi
    have hc := mass _ i he hn
    have sub : (Finset.univ.filter fun u => E u (orient w) i) ⊆
        Finset.univ.filter fun u => Use (E u) w := by
      intro u h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj => ?_⟩
      have e : i=j := Finset.singleton_inj.mp (hi.symm.trans hj)
      rw [← e]; exact (Finset.mem_filter.mp h).2
    have hh := hc.trans (Nat.mul_le_mul_left 33554432 (Finset.card_le_card sub))
    unfold eta
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (33554432:ℝ)]
    exact_mod_cast hh
  have avg : eta * b * x * (Fintype.card Ω : ℝ) ≤ ∑ u, wtSet (fun _ => x) (W u) := by
    unfold W wtSet
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm,show eta * b * x * (Fintype.card Ω : ℝ) =
      eta * (Fintype.card Ω : ℝ) * ((b:ℝ) * x) by ring, ← ht, Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hu w hw) (wtWord_nonneg (fun _ => hx.le) w)
  obtain ⟨u,hw⟩ := exists_ge_of_avg_ge hpos avg
  exact ⟨_,hs u,hw⟩

theorem from_local (h : ∀ b : ℕ, 7 ≤ b → LocalCertificate b) :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (22296926 / 10000000 : ℝ) < capSetConstant :=
  conditional_growth (flag_prices (of_local (by decide) (h 253 (by decide)))
    (of_local (by decide) (h 647 (by decide))) (of_local (by decide) (h 143 (by decide)))
    (of_local (by decide) (h 184 (by decide))))

#print axioms safe_of_edges
#print axioms of_local
#print axioms from_local
end C4aCapSet.Flag
