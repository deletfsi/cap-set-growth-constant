module
public import CapSetLowerBound.PivotShift
/-!
# Four of eight boundary rows

Fourteen affine planes of the binary cube, in a fixed labelling. A
single deletion or a single addition determines the original plane.
-/
@[expose] public section
namespace C4aCapSet
noncomputable section
variable {b k : ℕ}

def planeMask (i : Fin 14) : ℕ :=
  [15,51,195,85,165,153,105,150,102,90,170,60,204,240][i.val]!

def tile (b k m : ℕ) : Finset (Fin b) :=
  Finset.univ.filter fun q : Fin b => q.val < k - 4 ∨
    (q.val < k + 4 ∧ m.testBit (q.val - (k - 4)) = true)

def PlaneProfile (k : ℕ) (P : Finset (Fin b)) : Prop :=
  4 ≤ k ∧ k + 4 ≤ b ∧ ∃ i : Fin 14, P = tile b k (planeMask i)

instance planeDec (k : ℕ) (P : Finset (Fin b)) : Decidable (PlaneProfile k P) := by
  unfold PlaneProfile; infer_instance

lemma mem_tile (m : ℕ) (q : Fin b) :
    q ∈ tile b k m ↔ q.val < k - 4 ∨
     (q.val < k + 4 ∧ m.testBit (q.val - (k - 4)) = true) := by simp [tile]

private lemma local_sep : ∀ i j : Fin 14, i ≠ j → ∃ x y : Fin 8, x ≠ y ∧
    (planeMask i).testBit x.val = true ∧ (planeMask j).testBit x.val = false ∧
    (planeMask i).testBit y.val = true ∧ (planeMask j).testBit y.val = false := by
  set_option maxHeartbeats 2000000 in decide +kernel

private lemma local_dual : ∀ i : Fin 14, ∃ j : Fin 14, ∀ r : Fin 8,
    (planeMask j).testBit r.val = true ↔ (planeMask i).testBit (7 - r.val) ≠ true := by
  decide +kernel

def site (k : ℕ) (hk : 4 ≤ k) (hu : k + 4 ≤ b) (x : Fin 8) : Fin b :=
  ⟨k - 4 + x.val, by omega⟩

lemma site_tile (hk : 4 ≤ k) (hu : k + 4 ≤ b) (x : Fin 8) (m : ℕ) :
    site k hk hu x ∈ tile b k m ↔ m.testBit x.val = true := by
  rw [mem_tile]
  simp only [site, Nat.add_sub_cancel_left]
  have h1 : ¬ k - 4 + x.val < k - 4 := by omega
  have h2 : k - 4 + x.val < k + 4 := by omega
  simp [h1,h2]

lemma plane_gap (hk : 4 ≤ k) (hu : k + 4 ≤ b) (i j : Fin 14) (h : i ≠ j) :
    2 ≤ (tile b k (planeMask i) \ tile b k (planeMask j)).card := by
  obtain ⟨x,y,hxy,xi,xj,yi,yj⟩ := local_sep i j h
  have sub : {site k hk hu x, site k hk hu y} ⊆
      tile b k (planeMask i) \ tile b k (planeMask j) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl <;> simp [site_tile,xi,xj,yi,yj]
  have ne : site k hk hu x ≠ site k hk hu y := by
    intro he
    exact hxy (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he)))
  simpa [Finset.card_pair ne] using Finset.card_le_card sub

lemma plane_close {P R : Finset (Fin b)} (hp : PlaneProfile k P) (hr : PlaneProfile k R)
    (h : (P \ R).card ≤ 1) : P = R := by
  obtain ⟨hk,hu,i,rfl⟩ := hp
  obtain ⟨_,_,j,rfl⟩ := hr
  by_cases hij : i = j
  · rw [hij]
  · have := plane_gap hk hu i j hij; omega

lemma plane_dual (V : BinGL b) (X : Finset (Fin b)) (h : PlaneProfile X.card (pivotRows (colSpan V.1 X))) :
    PlaneProfile Xᶜ.card (pivotRows (colSpan (dualGL V).1 Xᶜ)) := by
  have ht : X.card + Xᶜ.card = b := by simp
  obtain ⟨hl,hu,i,hi⟩ := h
  obtain ⟨j,hj⟩ := local_dual i
  refine ⟨by omega, by omega, j, ?_⟩
  ext q
  rw [pivot_dual_iff, hi, mem_tile, mem_tile, Fin.val_rev]
  by_cases a : q.val < Xᶜ.card - 4
  · have ha : ¬ b - (q.val + 1) < X.card + 4 := by omega
    have hb : ¬ b - (q.val + 1) < X.card - 4 := by omega
    simp [a,ha,hb]
  by_cases c : q.val < Xᶜ.card + 4
  · let x : Fin 8 := ⟨q.val - (Xᶜ.card - 4), by omega⟩
    have ha : b - (q.val + 1) < X.card + 4 := by omega
    have hb : ¬ b - (q.val + 1) < X.card - 4 := by omega
    have he : b - (q.val + 1) - (X.card - 4) = 7 - x.val := by dsimp [x]; omega
    simp only [a,c,ha,hb,false_or,true_and,he]
    exact (hj x).symm
  · have ha : b - (q.val + 1) < X.card - 4 := by omega
    simp [a,c,ha]

def pickPlane (k : ℕ) (Q : Finset (Fin b)) (upper : Bool) : Finset (Fin b) := by
  classical
  let ok := fun P : Finset (Fin b) => PlaneProfile k P ∧
    if upper then Q ⊆ P ∧ (P \ Q).card = 1 else P ⊆ Q ∧ (Q \ P).card = 1
  exact if h : ∃ P, ok P then h.choose else ∅

lemma pick_up {P Q : Finset (Fin b)} (h : PlaneProfile k P)
    (hs : Q ⊆ P) (hc : (P \ Q).card = 1) : pickPlane k Q true = P := by
  unfold pickPlane
  simp only [↓reduceIte]
  split <;> rename_i he
  · obtain ⟨hh, hh', _⟩ := he.choose_spec
    symm
    apply plane_close h hh
    refine le_trans ?_ hc.le
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hh')
  · exact (he ⟨P,h,hs,hc⟩).elim

lemma pick_down {P Q : Finset (Fin b)} (h : PlaneProfile k P)
    (hs : P ⊆ Q) (hc : (Q \ P).card = 1) : pickPlane k Q false = P := by
  unfold pickPlane
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> rename_i he
  · obtain ⟨hh, hh', _⟩ := he.choose_spec
    apply plane_close hh h
    refine le_trans ?_ hc.le
    exact Finset.card_le_card (Finset.sdiff_subset_sdiff hh' (Finset.Subset.refl _))
  · exact (he ⟨P,h,hs,hc⟩).elim

end
end C4aCapSet
