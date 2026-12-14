module
public import CapSetLowerBound.BinGLAndJacobi

/-!
# Moving a pivot down one row

An injection with one binary label bounds the loss for an adjacent
interchange. The complementary column set of the inverse transpose
has the reversed complementary pivot profile.
-/
@[expose] public section
namespace C4aCapSet
open scoped Matrix
noncomputable section
variable {b : ℕ}

private def moveMat (i j : Fin b) (t : ZMod 2) (V : BinGL b) :
    Matrix (Fin b) (Fin b) (ZMod 2) :=
  Matrix.of fun r => if r = i then V.1 j - t • V.1 i else if r = j then V.1 i else V.1 r

private lemma moveVec (i j : Fin b) (t : ZMod 2) (V : BinGL b) (x : Fin b → ZMod 2) (r : Fin b) :
    (moveMat i j t V).mulVec x r =
    if r = i then V.1.mulVec x j - t * V.1.mulVec x i else if r = j then V.1.mulVec x i else V.1.mulVec x r := by
  simp only [moveMat, Matrix.mulVec, Matrix.of_apply]
  split_ifs <;> simp [dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private def moveGL (i j : Fin b) (hn : i ≠ j) (t : ZMod 2) (V : BinGL b) : BinGL b :=
  ⟨moveMat i j t V, by
    intro x y h
    have hj := congrFun h j
    simp only [moveVec, Ne.symm hn, ↓reduceIte] at hj
    apply V.2
    ext1 r
    by_cases hr : r = i
    · exact hr ▸ hj
    by_cases hr' : r = j
    · have hi := congrFun h i
      simp only [moveVec, ↓reduceIte, hj, sub_left_inj] at hi
      exact hr' ▸ hi
    simpa only [moveVec, hr, hr', ↓reduceIte] using congrFun h r⟩

private lemma moveGL_inj (i j : Fin b) (hn : i ≠ j) (t : ZMod 2) :
    Function.Injective (moveGL i j hn t) := by
  intro U V h
  have he : moveMat i j t U = moveMat i j t V := congrArg Subtype.val h
  apply Subtype.ext
  ext r c
  have hj := congrArg (fun M : Matrix (Fin b) (Fin b) (ZMod 2) => M j c) he
  simp only [moveMat, Matrix.of_apply, Ne.symm hn, ↓reduceIte] at hj
  by_cases hr : r = i
  · subst r; exact hj
  by_cases hr' : r = j
  · have hi := congrArg (fun M : Matrix (Fin b) (Fin b) (ZMod 2) => M i c) he
    simp only [moveMat, Matrix.of_apply, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, hj, sub_left_inj] at hi
    subst r; exact hi
  simpa only [moveMat, Matrix.of_apply, hr, hr', ↓reduceIte] using congrArg
    (fun M : Matrix (Fin b) (Fin b) (ZMod 2) => M r c) he

private lemma choose_move (X : Finset (Fin b)) (V : BinGL b) (i j : Fin b)
    (hadj : i.val + 1 = j.val) (hn : i ≠ j)
    (hi : i ∈ pivotRows (colSpan V.1 X)) (hj : j ∉ pivotRows (colSpan V.1 X)) :
    ∃ t, pivotRows (colSpan (moveGL i j hn t V).1 X) =
      insert j ((pivotRows (colSpan V.1 X)).erase i) := by
  obtain ⟨v,hv,hz,hnz⟩ := (mem_pivotRows_iff _ _).mp hi
  obtain ⟨x, hx, rfl⟩ := (mem_colSpan_iff _ _ _).mp hv
  let t := V.1.mulVec x j
  let M := moveGL i j hn t V
  have he (y : Fin b → ZMod 2) (r : Fin b) :
      M.1.mulVec y r =
      if r = i then V.1.mulVec y j - t * V.1.mulVec y i else if r = j then V.1.mulVec y i else V.1.mulVec y r :=
    moveVec ..
  refine ⟨t, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro r hr
    rw [mem_pivotRows_iff]
    rcases Finset.mem_insert.mp hr with h | h
    · subst r
      refine ⟨M.1.mulVec x, (mem_colSpan_iff _ _ _).mpr ⟨x,hx,rfl⟩, ?_, ?_⟩
      · intro q hq
        rw [he]
        split_ifs with a c
        · simp [t, zmod2_eq_one_of_ne_zero hnz]
        · omega
        · exact hz q (by omega)
      · simpa only [he, Ne.symm hn, ↓reduceIte] using hnz
    · obtain ⟨hi',hp⟩ := Finset.mem_erase.mp h
      have hj' : r ≠ j := by rintro rfl; contradiction
      obtain ⟨w,hw,hw0,hw1⟩ := (mem_pivotRows_iff _ _).mp hp
      obtain ⟨y, hy, rfl⟩ := (mem_colSpan_iff _ _ _).mp hw
      refine ⟨M.1.mulVec y, (mem_colSpan_iff _ _ _).mpr ⟨y,hy,rfl⟩, ?_, ?_⟩
      · intro q hq
        rw [he]
        split_ifs with a c
        · rw [hw0 j (by omega), hw0 i (by omega), mul_zero, sub_zero]
        · exact hw0 i (by omega)
        · exact hw0 q hq
      · simpa only [he, hi', hj', ↓reduceIte] using hw1
  · rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_erase.mp h).2),
        Finset.card_erase_add_one hi, card_pivotRows_colSpan M.2, card_pivotRows_colSpan V.2]

def patternCount (X P : Finset (Fin b)) : ℕ := by
  classical exact Fintype.card {V : BinGL b // pivotRows (colSpan V.1 X) = P}

lemma count_shift (X P : Finset (Fin b)) (i j : Fin b)
    (hadj : i.val + 1 = j.val) (hi : i ∈ P) (hj : j ∉ P) :
    patternCount X P ≤ 2 * patternCount X (insert j (P.erase i)) := by
  classical
  have hn : i ≠ j := by omega
  let A := {V : BinGL b // pivotRows (colSpan V.1 X) = P}
  let B := {V : BinGL b // pivotRows (colSpan V.1 X) = insert j (P.erase i)}
  have h (a : A) : ∃ t, pivotRows (colSpan (moveGL i j hn t a.val).1 X) = insert j (P.erase i) := by
    have ha := a.property
    obtain ⟨t,ht⟩ := choose_move X a.val i j hadj hn (by rw [ha]; exact hi) (by rw [ha]; exact hj)
    exact ⟨t,ht.trans (by rw [ha])⟩
  choose t ht using h
  let f : A → ZMod 2 × B := fun a => ⟨t a, ⟨moveGL i j hn (t a) a.val, ht a⟩⟩
  have hf : Function.Injective f := by
    intro a c heq
    have ht' : t a = t c := congrArg Prod.fst heq
    have he : moveGL i j hn (t a) a.val = moveGL i j hn (t c) c.val :=
      congrArg (fun z => z.2.val) heq
    rw [ht'] at he
    exact Subtype.ext (moveGL_inj i j hn _ he)
  have hl := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, ZMod.card] at hl
  exact hl

theorem pivot_dual_avoid (V : BinGL b) (X : Finset (Fin b)) (r : Fin b)
    (hr : r ∈ pivotRows (colSpan V.1 X)) :
    r.rev ∉ pivotRows (colSpan (dualGL V).1 Xᶜ) := by
  intro he
  obtain ⟨v,hv,hv0,hv1⟩ := (mem_pivotRows_iff _ _).mp hr
  obtain ⟨w,hw,hw0,hw1⟩ := (mem_pivotRows_iff _ _).mp he
  obtain ⟨z, hz, rfl⟩ := (mem_colSpan_iff _ _ _).mp hv
  obtain ⟨x, hx, rfl⟩ := (mem_colSpan_iff _ _ _).mp hw
  let y := (invMat V)ᵀ.mulVec x
  have hUy : (V.1)ᵀ.mulVec y = x := by
    unfold y
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, invMat_mul, Matrix.transpose_one, Matrix.one_mulVec]
  have hy (q : Fin b) : (dualGL V).1.mulVec x q.rev = y q := by
    change (revPermMat b * (invMat V)ᵀ).mulVec x q.rev = _
    rw [← Matrix.mulVec_mulVec, revPermMat_mulVec, Fin.rev_rev]
  have hdot : dotProduct (V.1.mulVec z) y = dotProduct z ((V.1)ᵀ.mulVec y) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Matrix.transpose_apply]; ring
  rw [hUy, show dotProduct z x = 0 from by
    apply Finset.sum_eq_zero; intro c _
    by_cases hc : c ∈ X <;> [simp [hx c (by simpa using hc)]; simp [hz c hc]]] at hdot
  unfold dotProduct at hdot
  rw [Finset.sum_eq_single r] at hdot
  · rw [hy] at hw1
    exact zmod2_mul_ne_zero hv1 hw1 hdot
  · intro q _ hq
    rcases lt_or_gt_of_ne hq with h | h
    · simp [hv0 q h]
    · rw [← hy q, hw0 _ (by simp [Fin.val_rev, Fin.lt_def]; omega), mul_zero]
  · simp

lemma pivot_dual_iff (V : BinGL b) (X : Finset (Fin b)) (r : Fin b) :
    r ∈ pivotRows (colSpan (dualGL V).1 Xᶜ) ↔ r.rev ∉ pivotRows (colSpan V.1 X) := by
  let L := pivotRows (colSpan (dualGL V).1 Xᶜ)
  let R := Finset.univ.filter fun i : Fin b => i.rev ∉ pivotRows (colSpan V.1 X)
  have hsub : L ⊆ R := fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hh =>
    pivot_dual_avoid V X q.rev hh (by rwa [Fin.rev_rev])⟩
  have hcard : R.card = Xᶜ.card := by
    have he : R = (pivotRows (colSpan V.1 X))ᶜ.image Fin.rev := by
      ext i; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_compl]
      exact ⟨fun h => ⟨i.rev,h,Fin.rev_rev _⟩,by rintro ⟨q,hq,rfl⟩; simpa⟩
    rw [he, Finset.card_image_of_injective _ (fun i j hij => by simpa using congrArg Fin.rev hij)]
    simp [Finset.card_compl, card_pivotRows_colSpan V.2]
  have heq := Finset.eq_of_subset_of_card_le hsub (by simp [L, hcard, card_pivotRows_colSpan (dualGL V).2])
  exact (show r ∈ L ↔ r.rev ∉ pivotRows (colSpan V.1 X) by rw [heq]; simp [R])

end
end C4aCapSet
