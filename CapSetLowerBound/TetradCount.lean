module
public import CapSetLowerBound.Tetrads
public import CapSetLowerBound.SchurPivotAndQPoch
/-!
# Counting the boundary profiles

Each checked path starts at 00001111 and moves one marked bit at a
time. At most one bit of information is lost at each move.
-/
@[expose] public section
namespace C4aCapSet
noncomputable section
variable {b k : ℕ}

private def moves (i : Fin 14) : List (Fin 7) :=
  [[],
   [3,4,2,3],
   [3,4,5,6,2,3,4,5],
   [3,4,5,2,3,1],
   [3,4,5,6,2,3,4,1],
   [3,4,5,6,2,3,1,2],
   [3,4,5,2,3,4,1,2],
   [3,4,5,6,2,3,1,0],
   [3,4,5,2,3,4,1,0],
   [3,4,5,2,3,1,2,0],
   [3,4,5,6,2,3,4,1,2,0],
   [3,4,2,3,1,2,0,1],
   [3,4,5,6,2,3,4,5,1,2,0,1],
   [3,4,5,6,2,3,4,5,1,2,3,4,0,1,2,3]][i.val]!

private def validMove (m : ℕ) (x : Fin 7) : Bool :=
  m.testBit x.val && ! m.testBit (x.val + 1) &&
   (List.range 8).all fun q =>
      (m + 2^x.val).testBit q == (q == x.val + 1 || (q != x.val && m.testBit q))

private def reaches (m goal : ℕ) : List (Fin 7) → Bool
  | [] => m == goal
  | x :: xs => validMove m x && reaches (m + 2^x.val) goal xs

private lemma all_paths : ∀ i : Fin 14,
    reaches 15 (planeMask i) (moves i) = true ∧ (moves i).length ≤ 16 := by decide +kernel

private theorem total_mass : (∑ i : Fin 14, 2^(16 - (moves i).length) : ℕ) = 72785 := by
  decide +kernel

private lemma base_tile (hk : 4 ≤ k) :
    tile b k 15 = prefixSet b k := by
  have hb : ∀ r : Fin 8, Nat.testBit 15 r.val = true ↔ r.val < 4 := by decide
  ext q
  rw [mem_tile]
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : q.val < k + 4
  · rw [hb ⟨q.val - (k-4), by omega⟩]; simp only; omega
  · omega

private lemma count_move (X : Finset (Fin b)) (hk : 4 ≤ k) (hu : k + 4 ≤ b)
    (m : ℕ) (x : Fin 7) (h : validMove m x = true) :
    patternCount X (tile b k m) ≤ 2 * patternCount X (tile b k (m + 2^x.val)) := by
  simp only [validMove, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  let i := site k hk hu ⟨x.val, by omega⟩
  let j := site k hk hu ⟨x.val + 1, by omega⟩
  have he : tile b k (m + 2^x.val) = insert j ((tile b k m).erase i) := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_erase, mem_tile, ne_eq, Fin.ext_iff]
    have fi : i.val = k - 4 + x.val := rfl
    have fj : j.val = k - 4 + (x.val + 1) := rfl
    rw [fi,fj]
    by_cases hl : q.val < k - 4
    · omega
    by_cases hh : q.val < k + 4
    · have heq := h.2 (q.val - (k - 4)) (by omega)
      rw [beq_iff_eq] at heq
      rw [heq]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
      have h0 : q.val - (k - 4) = x.val ↔ q.val = k - 4 + x.val := by omega
      have h1 : q.val - (k - 4) = x.val + 1 ↔ q.val = k - 4 + (x.val + 1) := by omega
      simp only [hl, hh, false_or, true_and, ne_eq, h0, h1]
    · omega
  rw [he]
  apply count_shift
  · simp only [i, j, site]; omega
  · exact (site_tile hk hu _ _).mpr h.1.1
  · intro heq
    have hn : m.testBit (x.val+1) = true := (site_tile hk hu _ _).mp heq
    simp [hn] at h

private lemma count_path (X : Finset (Fin b)) (hk : 4 ≤ k) (hu : k + 4 ≤ b)
    (m n : ℕ) (xs : List (Fin 7)) (h : reaches m n xs = true) :
    patternCount X (tile b k m) ≤ 2^xs.length * patternCount X (tile b k n) := by
  induction xs generalizing m with
  | nil =>
    simp [reaches] at h
    simp [h]
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    rw [List.length_cons, pow_succ', mul_assoc]
    exact (count_move X hk hu m x ha).trans (Nat.mul_le_mul_left 2 (ih _ hb))

lemma profile_count (X : Finset (Fin b)) (hk : 4 ≤ X.card) (hu : X.card + 4 ≤ b) :
    72785 * patternCount X (prefixSet b X.card) ≤
      65536 * Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} := by
  classical
  let Ti := fun i : Fin 14 => tile b X.card (planeMask i)
  let F := fun i : Fin 14 => {V : BinGL b // pivotRows (colSpan V.1 X) = Ti i}
  let G := {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))}
  let f : (Σ i, F i) → G := fun ⟨i,v⟩ => ⟨v.val, hk,hu,i,v.property⟩
  have hf : Function.Injective f := by
    rintro ⟨i,⟨u,hu'⟩⟩ ⟨j,⟨v,hv'⟩⟩ h
    have he : u = v := congrArg Subtype.val h
    subst v
    have hij : i = j := by
      by_contra hn
      have h2 : 2 ≤ (Ti i \ Ti j).card := plane_gap hk hu i j hn
      rw [hu'.symm.trans hv'] at h2
      simp at h2
    subst j; rfl
  have hinj := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hinj
  refine le_trans ?_ (Nat.mul_le_mul_left 65536 hinj)
  rw [← total_mass, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hc := count_path X hk hu 15 (planeMask i) (moves i) (all_paths i).1
  rw [base_tile hk] at hc
  refine le_trans (Nat.mul_le_mul_left _ hc) ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (all_paths i).2]
  exact le_rfl

theorem profile_prob_ge (X : Finset (Fin b)) (hk : 4 ≤ X.card) (hu : X.card + 4 ≤ b) :
    (32073121 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ) ≤
      (Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} : ℝ) := by
  have hc : (72785 : ℝ) * patternCount X (prefixSet b X.card) ≤
      65536 * (Fintype.card {V : BinGL b // PlaneProfile X.card (pivotRows (colSpan V.1 X))} : ℝ) := by
    exact_mod_cast profile_count X hk hu
  have hh : (28878809 : ℝ) / 100000000 * Fintype.card (BinGL b) ≤
      (patternCount X (prefixSet b X.card) : ℝ) := by
    unfold patternCount
    convert contiguous_pivot_prob_ge X
  linarith only [hc,hh,Nat.cast_nonneg (α := ℝ) (Fintype.card (BinGL b))]

end
end C4aCapSet
