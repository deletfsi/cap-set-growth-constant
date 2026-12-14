module

public import CapSetLowerBound.Tetrads

public import CapSetLowerBound.SchurPivotAndQPoch

/-!
# Node Partitions, Affine Plane Readers, and Mixed-Line Separation

Defines word coordinate sets (`zeroSet`, `posSet`, `negSet`, `coordSum`),
upper/lower readers (`upperRead`, `lowerRead`), the zero-table node coloring
(`nodeColor`, `signedNodeColor`), and proves mixed-line separation
(`commonLower_colors_ne`, `commonUpper_colors_ne`, `cyclic_edges_impossible`).
-/

@[expose] public section

namespace C4aCapSet

section

def zeroSet {b : ℕ} (w : Fin b → ZMod 3) : Finset (Fin b) := Finset.univ.filter fun i => w i = 0
def posSet {b : ℕ} (w : Fin b → ZMod 3) : Finset (Fin b) := Finset.univ.filter fun i => w i = 1
def negSet {b : ℕ} (w : Fin b → ZMod 3) : Finset (Fin b) := Finset.univ.filter fun i => w i = 2
def coordSum {b : ℕ} (w : Fin b → ZMod 3) : ZMod 3 := ∑ i : Fin b, w i
abbrev AllNonzero (b : ℕ) := {w : Fin b → ZMod 3 // ∀ i, w i ≠ 0}

lemma zmod3_add_eq_zero_of_ne_zero : ∀ {a b c : ZMod 3}, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → a = b ∧ b = c := by decide
lemma zmod3_pair_sum_zero : ∀ {a b : ZMod 3}, a ≠ 0 → b ≠ 0 → a + b = 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
lemma zmod3_neg_of_ne_zero : ∀ {a : ZMod 3}, a ≠ 0 → (-a) ≠ a := by decide
lemma zmod3_two_mul_inj : ∀ {a b : ZMod 3}, 2 * a = 2 * b → a = b := by decide
lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma apply_eq_zero_of_zeroSet_eq_singleton {b : ℕ} {w : Fin b → ZMod 3} {z0 : Fin b}
    (h : zeroSet w = {z0}) : w z0 = 0 := by
  have hz : z0 ∈ zeroSet w := h ▸ Finset.mem_singleton_self z0
  exact (Finset.mem_filter.1 hz).2

lemma eq_of_zeroSet_eq_singleton {b : ℕ} {w : Fin b → ZMod 3} {z0 r : Fin b}
    (h : zeroSet w = {z0}) (hr : w r = 0) : r = z0 :=
  Finset.mem_singleton.1 (by rw [← h]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)

private lemma filter_eq_disjoint {b : ℕ} (w : Fin b → ZMod 3) {a c : ZMod 3} (hac : a ≠ c) :
    Disjoint (Finset.univ.filter fun i => w i = a) (Finset.univ.filter fun i => w i = c) :=
  Finset.disjoint_left.2 fun _ h1 h2 => hac ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

lemma posSet_disjoint_negSet {b : ℕ} (w : Fin b → ZMod 3) : Disjoint (posSet w) (negSet w) :=
  filter_eq_disjoint w (by decide)
lemma zeroSet_disjoint_posSet {b : ℕ} (w : Fin b → ZMod 3) : Disjoint (zeroSet w) (posSet w) :=
  filter_eq_disjoint w (by decide)
lemma zeroSet_disjoint_negSet {b : ℕ} (w : Fin b → ZMod 3) : Disjoint (zeroSet w) (negSet w) :=
  filter_eq_disjoint w (by decide)

private lemma partition_word_sets {b : ℕ} (w : Fin b → ZMod 3) :
    zeroSet w ∪ (posSet w ∪ negSet w) = Finset.univ ∧
    Disjoint (zeroSet w) (posSet w ∪ negSet w) ∧ Disjoint (posSet w) (negSet w) := by
  refine ⟨?_, Finset.disjoint_union_right.2 ⟨zeroSet_disjoint_posSet w, zeroSet_disjoint_negSet w⟩,
    posSet_disjoint_negSet w⟩
  ext i; simp only [Finset.mem_union, zeroSet, posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact zmod3_cases (w i)

lemma card_partition_word {b : ℕ} (w : Fin b → ZMod 3) : (zeroSet w).card + (posSet w).card + (negSet w).card = b := by
  rcases partition_word_sets w with ⟨hu, hd1, hd2⟩
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma coordSum_eq_card_sub {b : ℕ} (w : Fin b → ZMod 3) : coordSum w = ((posSet w).card : ZMod 3) - ((negSet w).card : ZMod 3) := by
  rcases partition_word_sets w with ⟨hu, hd1, hd2⟩
  unfold coordSum; rw [← hu, Finset.sum_union hd1, Finset.sum_union hd2]
  have h0 : ∑ i ∈ zeroSet w, w i = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.1 hi).2
  have h1 : ∑ i ∈ posSet w, w i = ((posSet w).card : ZMod 3) := by
    calc ∑ i ∈ posSet w, w i = ∑ _i ∈ posSet w, (1 : ZMod 3) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.1 hi).2
      _ = ((posSet w).card : ZMod 3) := by simp
  have h2 : ∑ i ∈ negSet w, w i = -((negSet w).card : ZMod 3) := by
    calc ∑ i ∈ negSet w, w i = ∑ _i ∈ negSet w, (-1 : ZMod 3) := Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.1 hi).2]; decide
      _ = -((negSet w).card : ZMod 3) := by simp
  rw [h0, h1, h2, zero_add, sub_eq_add_neg]

lemma negSet_eq_compl_posSet {b : ℕ} {w : Fin b → ZMod 3} (hz : zeroSet w = ∅) : negSet w = (posSet w)ᶜ := by
  ext i; simp only [negSet, posSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne0 : w i ≠ 0 := fun h => by
    have : i ∈ zeroSet w := Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩
    rw [hz] at this; exact Finset.notMem_empty i this
  rcases zmod3_cases (w i) with h | h | h
  · exact absurd h hne0
  · simp [h]; decide
  · simp [h]; decide

noncomputable def uniqueElemOpt {α : Type*} (S : Finset α) : Option α :=
  if h : S.card = 1 then some (Finset.card_eq_one.1 h).choose else none

lemma uniqueElemOpt_eq_some {α : Type*} {S : Finset α} {x : α} (h : S = {x}) : uniqueElemOpt S = some x := by
  have hc : S.card = 1 := by rw [h, Finset.card_singleton]
  unfold uniqueElemOpt; simp only [hc, ↓reduceDIte]; congr 1
  exact (Finset.singleton_injective (h.symm.trans (Finset.card_eq_one.1 hc).choose_spec)).symm

noncomputable def upperRead {b : ℕ} (M : Matrix (Fin b) (Fin b) (ZMod 2)) (s : ℕ) (U : Finset (Fin b)) (d : Fin b) : ZMod 2 :=
  match uniqueElemOpt (pickPlane (s + 2) (pivotRows (colSpan M U)) true \ pivotRows (colSpan M U)) with | some r => basisVec (colSpan M U) d r | none => 0

noncomputable def lowerRead {b : ℕ} (M : Matrix (Fin b) (Fin b) (ZMod 2)) (s : ℕ) (S : Finset (Fin b)) (d : Fin b) : ZMod 2 :=
  match uniqueElemOpt (pivotRows (colSpan M S) \ pickPlane (s - 1) (pivotRows (colSpan M S)) false) with | some r => basisVec (colSpan M S) r d | none => 0

def bitToNonzero (x : ZMod 2) : ZMod 3 := if x = 0 then 1 else 2
lemma bitToNonzero_ne_zero : ∀ x : ZMod 2, bitToNonzero x ≠ 0 := by decide
lemma bitToNonzero_sum_eq_zero_of_ne : ∀ {x y : ZMod 2}, x ≠ y → bitToNonzero x + bitToNonzero y = 0 := by decide
lemma bitToNonzero_ne_of_ne : ∀ {x y : ZMod 2}, x ≠ y → bitToNonzero x ≠ bitToNonzero y := by decide

noncomputable def orientedEdgeColor {b : ℕ} (M : BinGL b) (S : Finset (Fin b)) (z0 : Fin b) : Option (ZMod 3) :=
  match matchPivot b (pivotRows (colSpan M.1 S)) with
  | some d => if pivotRows (colSpan M.1 (insert z0 S)) = insert d (pivotRows (colSpan M.1 S)) then
      some (bitToNonzero (upperRead M.1 S.card (insert z0 S) d + lowerRead M.1 S.card S d)) else none
  | none => none

noncomputable def nodeColor (b : ℕ) (V : BinGL b) (w : Fin b → ZMod 3) : Option (ZMod 3) :=
  if (zeroSet w).card = 0 then
    if 4 ≤ (posSet w).card ∧ (posSet w).card + 4 ≤ b ∧
        PlaneProfile (posSet w).card (pivotRows (colSpan V.1 (posSet w))) then some 0 else none
  else if h1 : (zeroSet w).card = 1 then
    let z0 := (Finset.card_eq_one.1 h1).choose
    if (posSet w).card = 0 ∨ (posSet w).card = b - 1 then some 1
    else if 2 * (posSet w).card ≤ b - 1 then orientedEdgeColor V (posSet w) z0
    else orientedEdgeColor (dualGL V) (negSet w) z0
  else none

noncomputable def signedNodeColor (b : ℕ) (V : BinGL b) (ε : Bool) (w : Fin b → ZMod 3) : Option (ZMod 3) :=
  (nodeColor b V w).map fun c => if ε then c else -c

lemma nodeColor_allNonzero_iff {b : ℕ} (V : BinGL b) {w : Fin b → ZMod 3} (hz : zeroSet w = ∅) :
    nodeColor b V w = if 4 ≤ (posSet w).card ∧ (posSet w).card + 4 ≤ b ∧
      PlaneProfile (posSet w).card (pivotRows (colSpan V.1 (posSet w))) then some 0 else none := by
  unfold nodeColor; simp [hz]

lemma nodeColor_oneZero_eq {b : ℕ} (V : BinGL b) {w : Fin b → ZMod 3} {z0 : Fin b} (hz : zeroSet w = {z0}) :
    nodeColor b V w =
      if (posSet w).card = 0 ∨ (posSet w).card = b - 1 then some 1
      else if 2 * (posSet w).card ≤ b - 1 then orientedEdgeColor V (posSet w) z0
      else orientedEdgeColor (dualGL V) (negSet w) z0 := by
  have hc1 : (zeroSet w).card = 1 := by rw [hz, Finset.card_singleton]
  have hch : (Finset.card_eq_one.1 hc1).choose = z0 :=
    (Finset.singleton_injective (hz.symm.trans (Finset.card_eq_one.1 hc1).choose_spec)).symm
  unfold nodeColor; simp only [hc1, one_ne_zero, ↓reduceIte, ↓reduceDIte, hch]

lemma nodeColor_some_zero_iff {b : ℕ} (V : BinGL b) (w : Fin b → ZMod 3) :
    nodeColor b V w = some 0 ↔
      zeroSet w = ∅ ∧ 4 ≤ (posSet w).card ∧ (posSet w).card + 4 ≤ b ∧
      PlaneProfile (posSet w).card (pivotRows (colSpan V.1 (posSet w))) := by
  by_cases hz0 : (zeroSet w).card = 0
  · have hze : zeroSet w = ∅ := Finset.card_eq_zero.1 hz0
    rw [nodeColor_allNonzero_iff V hze]; split_ifs with h
    · exact ⟨fun _ => ⟨hze, h⟩, fun _ => rfl⟩
    · exact ⟨fun h0 => (by cases h0), fun ⟨_, hc⟩ => absurd hc h⟩
  · by_cases hz1 : (zeroSet w).card = 1
    · rcases Finset.card_eq_one.1 hz1 with ⟨z0, hze⟩; rw [nodeColor_oneZero_eq V hze]
      have hne_emp : zeroSet w ≠ ∅ := by rw [hze]; exact Finset.singleton_ne_empty z0
      refine ⟨fun h0 => ?_, fun ⟨he, _⟩ => absurd he hne_emp⟩
      split_ifs at h0
      · cases h0
      · unfold orientedEdgeColor at h0; cases hm : matchPivot b (pivotRows (colSpan V.1 (posSet w))) with
        | none => rw [hm] at h0; cases h0
        | some d => rw [hm] at h0; dsimp only at h0; split_ifs at h0; exact absurd (Option.some.inj h0) (bitToNonzero_ne_zero _)
      · unfold orientedEdgeColor at h0; cases hm : matchPivot b (pivotRows (colSpan (dualGL V).1 (negSet w))) with
        | none => rw [hm] at h0; cases h0
        | some d => rw [hm] at h0; dsimp only at h0; split_ifs at h0; exact absurd (Option.some.inj h0) (bitToNonzero_ne_zero _)
    · unfold nodeColor; simp only [hz0, hz1, ↓reduceIte, ↓reduceDIte]
      exact ⟨fun h => (by cases h), fun ⟨he, _⟩ => absurd (by simp [he]) hz0⟩

lemma nodeColor_some_cases {b : ℕ} {V : BinGL b} {w : Fin b → ZMod 3} {c : ZMod 3}
    (h : nodeColor b V w = some c) : (zeroSet w = ∅ ∧ c = 0) ∨ ((zeroSet w).card = 1 ∧ c ≠ 0) := by
  by_cases hz0 : (zeroSet w).card = 0
  · have hze := Finset.card_eq_zero.1 hz0; rw [nodeColor_allNonzero_iff V hze] at h; split_ifs at h; cases h; exact Or.inl ⟨hze, rfl⟩
  · by_cases hz1 : (zeroSet w).card = 1
    · exact Or.inr ⟨hz1, fun hc0 => by subst hc0; have hze := ((nodeColor_some_zero_iff V w).1 h).1; rw [hze] at hz1; simp at hz1⟩
    · unfold nodeColor at h; simp only [hz0, hz1, ↓reduceIte, ↓reduceDIte] at h; cases h

lemma commonLower_colors_ne {b : ℕ} (M : BinGL b) {X : Finset (Fin b)} {i j : Fin b}
    (hi : i ∈ X) (hj : j ∈ X) (hij : i ≠ j)
    (hX : PlaneProfile X.card (pivotRows (colSpan M.1 X))) {c1 c2 : ZMod 3}
    (hc1 : orientedEdgeColor M (X.erase i |>.erase j) i = some c1)
    (hc2 : orientedEdgeColor M (X.erase i |>.erase j) j = some c2) : c1 ≠ c2 ∧ c1 + c2 = 0 := by
  classical
  set S := (X.erase i).erase j; set U1 := insert i S; set U2 := insert j S
  have hS_card : S.card + 2 = X.card := by
    have h1 : S.card = (X.erase i).card - 1 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
    have h2 : (X.erase i).card = X.card - 1 := Finset.card_erase_of_mem hi
    have hX2 : 2 ≤ X.card := by
      have := Finset.card_le_card (show ({i, j} : Finset (Fin b)) ⊆ X from fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hij] at this
    omega
  have hU1_eq : U1 = X.erase j := by ext x; simp only [U1, S, Finset.mem_insert, Finset.mem_erase]; by_cases hxi : x = i <;> simp [hxi, hij, hi]
  have hU2_eq : U2 = X.erase i := by ext x; simp only [U2, S, Finset.mem_insert, Finset.mem_erase]; by_cases hxj : x = j <;> simp [hxj, hij.symm, hj]
  have hU1_sub : U1 ⊆ X := hU1_eq ▸ Finset.erase_subset j X
  have hU2_sub : U2 ⊆ X := hU2_eq ▸ Finset.erase_subset i X
  have hU12_inter : U1 ∩ U2 = S := by ext x; simp only [Finset.mem_inter, hU1_eq, hU2_eq, S, Finset.mem_erase]; tauto
  unfold orientedEdgeColor at hc1 hc2
  cases hm : matchPivot b (pivotRows (colSpan M.1 S)) with
  | none => rw [hm] at hc1; cases hc1
  | some d =>
    rw [hm] at hc1 hc2; dsimp only at hc1 hc2; split_ifs at hc1 with hPU1; split_ifs at hc2 with hPU2; cases hc1; cases hc2
    have hPU_eq : pivotRows (colSpan M.1 U1) = pivotRows (colSpan M.1 U2) := hPU1.trans hPU2.symm
    have hPU1_sub : pivotRows (colSpan M.1 U1) ⊆ pivotRows (colSpan M.1 X) := by exact pivotRows_mono (colSpan_mono M.1 hU1_sub)
    have hdiff_card : (pivotRows (colSpan M.1 X) \ pivotRows (colSpan M.1 U1)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hPU1_sub, card_pivotRows_colSpan M.2 X,
        card_pivotRows_colSpan M.2 U1, hU1_eq, Finset.card_erase_of_mem hj]; omega
    rcases Finset.card_eq_one.1 hdiff_card with ⟨r, hr_eq⟩
    have hr_eq2 : pivotRows (colSpan M.1 X) \ pivotRows (colSpan M.1 U2) = {r} := by rw [← hPU_eq, hr_eq]
    have hu := pick_up hX hPU1_sub hdiff_card
    have hu2 := hu
    rw [hPU_eq] at hu2
    have hup1 : upperRead M.1 S.card U1 d = basisVec (colSpan M.1 U1) d r := by unfold upperRead; rw [hS_card, hu, uniqueElemOpt_eq_some hr_eq]
    have hup2 : upperRead M.1 S.card U2 d = basisVec (colSpan M.1 U2) d r := by unfold upperRead; rw [hS_card, hu2, uniqueElemOpt_eq_some hr_eq2]
    have hbits_ne : upperRead M.1 S.card U1 d + lowerRead M.1 S.card S d ≠ upperRead M.1 S.card U2 d + lowerRead M.1 S.card S d := by
      intro heq
      have hup_eq : basisVec (colSpan M.1 U1) d r = basisVec (colSpan M.1 U2) d r := by rw [← hup1, ← hup2]; exact add_right_cancel heq
      set v1 := basisVec (colSpan M.1 U1) d; set v2 := basisVec (colSpan M.1 U2) d
      have hd1 : d ∈ pivotRows (colSpan M.1 U1) := hPU1 ▸ Finset.mem_insert_self ..
      have hd2 : d ∈ pivotRows (colSpan M.1 U2) := hPU2 ▸ Finset.mem_insert_self ..
      have hv12 : v1 = v2 := sub_eq_zero.1 <| eq_zero_of_eq_zero_on_pivotRows
          ((colSpan M.1 X).sub_mem (colSpan_mono M.1 hU1_sub (basisVec_mem _ hd1)) (colSpan_mono M.1 hU2_sub (basisVec_mem _ hd2))) fun q hq => by
        by_cases hqU : q ∈ pivotRows (colSpan M.1 U1)
        · simp only [Pi.sub_apply, v1, v2, basisVec_apply _ hd1 hqU, basisVec_apply _ hd2 (hPU_eq ▸ hqU), sub_self]
        · have hqr : q = r := Finset.mem_singleton.1 (hr_eq ▸ Finset.mem_sdiff.2 ⟨hq, hqU⟩)
          subst hqr; exact sub_eq_zero.2 hup_eq
      have hv1_S : v1 ∈ colSpan M.1 S := by rw [← hU12_inter, ← colSpan_inf_of_inj M.2 U1 U2]; exact ⟨basisVec_mem _ hd1, hv12 ▸ basisVec_mem _ hd2⟩
      have hv1_0 : v1 = 0 := eq_zero_of_eq_zero_on_pivotRows hv1_S fun q hq => by
        have hqU1 : q ∈ pivotRows (colSpan M.1 U1) := hPU1 ▸ Finset.mem_insert_of_mem hq
        simp only [v1, basisVec_apply _ hd1 hqU1, show q ≠ d from fun he => matchPivot_not_mem hm (he ▸ hq), ↓reduceIte]
      have hone : v1 d = 1 := by simpa [v1] using basisVec_apply (colSpan M.1 U1) hd1 hd1
      rw [hv1_0, Pi.zero_apply] at hone; exact absurd hone (by decide)
    exact ⟨bitToNonzero_ne_of_ne hbits_ne, bitToNonzero_sum_eq_zero_of_ne hbits_ne⟩

lemma commonUpper_colors_ne {b : ℕ} (M : BinGL b) {X : Finset (Fin b)} {i j : Fin b}
    (hi : i ∉ X) (hj : j ∉ X) (hij : i ≠ j)
    (hX : PlaneProfile X.card (pivotRows (colSpan M.1 X))) {c1 c2 : ZMod 3}
    (hc1 : orientedEdgeColor M (insert j X) i = some c1)
    (hc2 : orientedEdgeColor M (insert i X) j = some c2) : c1 ≠ c2 ∧ c1 + c2 = 0 := by
  classical
  set S1 := insert j X; set S2 := insert i X; set U := insert i (insert j X)
  have hU_eq2 : insert j S2 = U := Finset.insert_comm j i X
  have hS1_card : S1.card = X.card + 1 := Finset.card_insert_of_notMem hj
  have hS2_card : S2.card = X.card + 1 := Finset.card_insert_of_notMem hi
  have hS12_inter : S1 ∩ S2 = X := by
    ext x; simp only [S1, S2, Finset.mem_inter, Finset.mem_insert]
    exact ⟨by rintro ⟨rfl | hx, rfl | hx2⟩ <;> [exact absurd rfl hij.symm; exact hx2; exact hx; exact hx], fun hx => ⟨Or.inr hx, Or.inr hx⟩⟩
  unfold orientedEdgeColor at hc1 hc2; rw [hU_eq2] at hc2
  cases hm1 : matchPivot b (pivotRows (colSpan M.1 S1)) with
  | none => rw [hm1] at hc1; cases hc1
  | some d1 =>
    rw [hm1] at hc1; dsimp only at hc1; split_ifs at hc1 with hPU1
    cases hm2 : matchPivot b (pivotRows (colSpan M.1 S2)) with
    | none => rw [hm2] at hc2; cases hc2
    | some d2 =>
      rw [hm2] at hc2; dsimp only at hc2; split_ifs at hc2 with hPU2; cases hc1; cases hc2
      have hPcard : (pivotRows (colSpan M.1 S1)).card = (pivotRows (colSpan M.1 S2)).card := by
        rw [card_pivotRows_colSpan M.2 S1, card_pivotRows_colSpan M.2 S2, hS1_card, hS2_card]
      have hPS_eq : pivotRows (colSpan M.1 S1) = pivotRows (colSpan M.1 S2) :=
        (matchPivot_upper_inj hPcard hm1 hm2 (hPU1.symm.trans hPU2)).1
      obtain rfl : d1 = d2 := (matchPivot_upper_inj hPcard hm1 hm2 (hPU1.symm.trans hPU2)).2
      set d := d1
      have hX_sub_PS1 : pivotRows (colSpan M.1 X) ⊆ pivotRows (colSpan M.1 S1) := by
        exact pivotRows_mono (colSpan_mono M.1 (Finset.subset_insert j X))
      have hdiff_card : (pivotRows (colSpan M.1 S1) \ pivotRows (colSpan M.1 X)).card = 1 := by
        rw [Finset.card_sdiff_of_subset hX_sub_PS1, card_pivotRows_colSpan M.2 S1, hS1_card,
          card_pivotRows_colSpan M.2 X]; omega
      rcases Finset.card_eq_one.1 hdiff_card with ⟨r, hr_eq⟩
      have hr_eq2 : pivotRows (colSpan M.1 S2) \ pivotRows (colSpan M.1 X) = {r} := by rw [← hPS_eq, hr_eq]
      have hl := pick_down hX hX_sub_PS1 hdiff_card
      have hl2 := hl
      rw [hPS_eq] at hl2
      have hlo1 : lowerRead M.1 S1.card S1 d = basisVec (colSpan M.1 S1) r d := by unfold lowerRead; rw [hS1_card, Nat.add_sub_cancel, hl, uniqueElemOpt_eq_some hr_eq]
      have hlo2 : lowerRead M.1 S2.card S2 d = basisVec (colSpan M.1 S2) r d := by unfold lowerRead; rw [hS2_card, Nat.add_sub_cancel, hl2, uniqueElemOpt_eq_some hr_eq2]
      have hbits_ne : upperRead M.1 S1.card U d + lowerRead M.1 S1.card S1 d ≠ upperRead M.1 S2.card U d + lowerRead M.1 S2.card S2 d := by
        rw [show upperRead M.1 S1.card U d = upperRead M.1 S2.card U d by rw [hS1_card, hS2_card]]
        intro heq
        have hlo_eq : basisVec (colSpan M.1 S1) r d = basisVec (colSpan M.1 S2) r d := by rw [← hlo1, ← hlo2]; exact add_left_cancel heq
        set w1 := basisVec (colSpan M.1 S1) r; set w2 := basisVec (colSpan M.1 S2) r
        have hr_mem : r ∈ pivotRows (colSpan M.1 S1) \ pivotRows (colSpan M.1 X) := hr_eq ▸ Finset.mem_singleton_self r
        have hr1 : r ∈ pivotRows (colSpan M.1 S1) := (Finset.mem_sdiff.1 hr_mem).1
        have hr2 : r ∈ pivotRows (colSpan M.1 S2) := hPS_eq ▸ hr1
        have hr_notX : r ∉ pivotRows (colSpan M.1 X) := by
          exact (Finset.mem_sdiff.1 hr_mem).2
        have hw12 : w1 = w2 := sub_eq_zero.1 <| eq_zero_of_eq_zero_on_pivotRows
            ((colSpan M.1 U).sub_mem (colSpan_mono M.1 (Finset.subset_insert i S1) (basisVec_mem _ hr1))
              (colSpan_mono M.1 (hU_eq2 ▸ Finset.subset_insert j S2) (basisVec_mem _ hr2))) fun q hq => by
          rw [hPU1, Finset.mem_insert] at hq; rcases hq with rfl | hqS1
          · exact sub_eq_zero.2 hlo_eq
          · simp only [Pi.sub_apply, w1, w2, basisVec_apply _ hr1 hqS1, basisVec_apply _ hr2 (hPS_eq ▸ hqS1), sub_self]
        have hw1_X : w1 ∈ colSpan M.1 X := by rw [← hS12_inter, ← colSpan_inf_of_inj M.2 S1 S2]; exact ⟨basisVec_mem _ hr1, hw12 ▸ basisVec_mem _ hr2⟩
        have hw1_0 : w1 = 0 := eq_zero_of_eq_zero_on_pivotRows hw1_X fun q hq => by
          have hqS1 : q ∈ pivotRows (colSpan M.1 S1) := pivotRows_mono (colSpan_mono M.1 (Finset.subset_insert j X)) hq
          simp only [w1, basisVec_apply _ hr1 hqS1, show q ≠ r from fun he => hr_notX (he ▸ hq), ↓reduceIte]
        have hone : w1 r = 1 := by simpa [w1] using basisVec_apply (colSpan M.1 S1) hr1 hr1
        rw [hw1_0, Pi.zero_apply] at hone; exact absurd hone (by decide)
      exact ⟨bitToNonzero_ne_of_ne hbits_ne, bitToNonzero_sum_eq_zero_of_ne hbits_ne⟩

lemma cyclic_edges_impossible {b : ℕ} (M : BinGL b) {A : Finset (Fin b)} {i j k : Fin b}
    (_hi : i ∉ A) (_hj : j ∉ A) (_hk : k ∉ A) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {d1 d2 d3 : Fin b}
    (hm1 : matchPivot b (pivotRows (colSpan M.1 (insert j A))) = some d1)
    (hU1 : pivotRows (colSpan M.1 (insert i (insert j A))) = insert d1 (pivotRows (colSpan M.1 (insert j A))))
    (hm2 : matchPivot b (pivotRows (colSpan M.1 (insert k A))) = some d2)
    (hU2 : pivotRows (colSpan M.1 (insert j (insert k A))) = insert d2 (pivotRows (colSpan M.1 (insert k A))))
    (hm3 : matchPivot b (pivotRows (colSpan M.1 (insert i A))) = some d3)
    (hU3 : pivotRows (colSpan M.1 (insert k (insert i A))) = insert d3 (pivotRows (colSpan M.1 (insert i A)))) : False := by
  classical
  set P1 := pivotRows (colSpan M.1 (insert j A))
  set P2 := pivotRows (colSpan M.1 (insert k A))
  set P3 := pivotRows (colSpan M.1 (insert i A))
  have hc1 : P1.card = A.card + 1 := by rw [card_pivotRows_colSpan M.2, Finset.card_insert_of_notMem _hj]
  have hc2 : P2.card = A.card + 1 := by rw [card_pivotRows_colSpan M.2, Finset.card_insert_of_notMem _hk]
  have hc3 : P3.card = A.card + 1 := by rw [card_pivotRows_colSpan M.2, Finset.card_insert_of_notMem _hi]
  have h31 : P3 ⊆ insert d1 P1 := hU1 ▸ pivotRows_mono (colSpan_mono M.1 fun x hx => by simp only [Finset.mem_insert] at hx ⊢; tauto)
  have h12 : P1 ⊆ insert d2 P2 := hU2 ▸ pivotRows_mono (colSpan_mono M.1 fun x hx => by simp only [Finset.mem_insert] at hx ⊢; tauto)
  have h23 : P2 ⊆ insert d3 P3 := hU3 ▸ pivotRows_mono (colSpan_mono M.1 fun x hx => by simp only [Finset.mem_insert] at hx ⊢; tauto)
  have hpair_eq : ∀ {P Q : Finset (Fin b)} {dP dQ : Fin b},
      P.card = Q.card → matchPivot b P = some dP → matchPivot b Q = some dQ →
      Q ⊆ insert dP P → P ⊆ insert dQ Q → P = Q := fun {P Q dP dQ} hcard hmp hmq hQP hPQ => by
    by_contra hne
    have hlt_card : P.card < (P ∪ Q).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left,
      fun heq => hne (Finset.eq_of_subset_of_card_le (by rw [heq]; exact Finset.subset_union_right) (by omega)).symm⟩)
    have hu1 : insert dP P = P ∪ Q := (Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.subset_insert dP P) hQP)
      (by rw [Finset.card_insert_of_notMem (matchPivot_not_mem hmp)]; omega)).symm
    have hu2 : insert dQ Q = P ∪ Q := (Finset.eq_of_subset_of_card_le (Finset.union_subset hPQ (Finset.subset_insert dQ Q))
      (by rw [Finset.card_insert_of_notMem (matchPivot_not_mem hmq)]; omega)).symm
    exact hne (matchPivot_upper_inj hcard hmp hmq (hu1.trans hu2.symm)).1
  by_cases h12eq : P1 = P2
  · have hd12 : d1 = d2 := (Option.some.inj (by rw [← hm1, h12eq, hm2])).symm
    have h23eq : P2 = P3 := hpair_eq (hc2.trans hc3.symm) hm2 hm3 (by rwa [← h12eq, ← hd12]) h23
    have h13eq := h12eq.trans h23eq; have hd13 : d1 = d3 := (Option.some.inj (by rw [← hm1, h13eq, hm3])).symm
    subst hd12 hd13; set d := d1
    have hPA_sub : pivotRows (colSpan M.1 A) ⊆ P1 := pivotRows_mono (colSpan_mono M.1 (Finset.subset_insert j A))
    have hdiff_c : (P1 \ pivotRows (colSpan M.1 A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hPA_sub, hc1, card_pivotRows_colSpan M.2 A]; omega
    rcases Finset.card_eq_one.1 hdiff_c with ⟨q, hq_eq⟩
    have hq_mem : q ∈ P1 \ pivotRows (colSpan M.1 A) := hq_eq ▸ Finset.mem_singleton_self q
    have hq1 := (Finset.mem_sdiff.1 hq_mem).1; have hq_notA := (Finset.mem_sdiff.1 hq_mem).2
    have hcontra : ∀ {x y : Fin b} (_ : x ≠ y)
        (hPx : pivotRows (colSpan M.1 (insert x A)) = P1) (hPy : pivotRows (colSpan M.1 (insert y A)) = P1)
        (hPxy : pivotRows (colSpan M.1 (insert x (insert y A))) = insert d P1),
        basisVec (colSpan M.1 (insert x A)) q d ≠ basisVec (colSpan M.1 (insert y A)) q d := fun {x y} hxy hPx hPy hPxy heq => by
      set vx := basisVec (colSpan M.1 (insert x A)) q; set vy := basisVec (colSpan M.1 (insert y A)) q
      have hqx : q ∈ pivotRows (colSpan M.1 (insert x A)) := hPx ▸ hq1; have hqy : q ∈ pivotRows (colSpan M.1 (insert y A)) := hPy ▸ hq1
      have hvxy : vx = vy := sub_eq_zero.1 <| eq_zero_of_eq_zero_on_pivotRows
          ((colSpan M.1 _).sub_mem (colSpan_mono M.1 (by intro z hz; simp at hz ⊢; tauto) (basisVec_mem _ hqx))
            (colSpan_mono M.1 (Finset.subset_insert x _) (basisVec_mem _ hqy))) fun r hr => by
        rw [hPxy, Finset.mem_insert] at hr; rcases hr with rfl | hr1
        · exact sub_eq_zero.2 heq
        · simp only [Pi.sub_apply, vx, vy, basisVec_apply _ hqx (hPx ▸ hr1), basisVec_apply _ hqy (hPy ▸ hr1), sub_self]
      have hinter : insert x A ∩ insert y A = A := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hz, rfl | hz2⟩ <;> [exact absurd rfl hxy; exact hz2; exact hz; exact hz], fun hz => ⟨Or.inr hz, Or.inr hz⟩⟩
      have hvx_A : vx ∈ colSpan M.1 A := by rw [← hinter, ← colSpan_inf_of_inj M.2]; exact ⟨basisVec_mem _ hqx, hvxy ▸ basisVec_mem _ hqy⟩
      have hvx0 : vx = 0 := eq_zero_of_eq_zero_on_pivotRows hvx_A fun r hr => by
        simp only [vx, basisVec_apply _ hqx (pivotRows_mono (colSpan_mono M.1 (Finset.subset_insert x A)) hr),
          show r ≠ q from fun he => hq_notA (he ▸ hr), ↓reduceIte]
      have hone : vx q = 1 := by simpa [vx] using basisVec_apply (colSpan M.1 (insert x A)) hqx hqx
      rw [hvx0, Pi.zero_apply] at hone; exact absurd hone (by decide)
    have hne_ij := hcontra hij h13eq.symm rfl hU1
    have hne_jk := hcontra hjk rfl h12eq.symm (by rw [hU2, h12eq])
    have hne_ki := hcontra hki h12eq.symm h13eq.symm (by rw [hU3, h13eq])
    change basisVec (colSpan M.1 (insert i A)) q d ≠ basisVec (colSpan M.1 (insert j A)) q d at hne_ij
    change basisVec (colSpan M.1 (insert j A)) q d ≠ basisVec (colSpan M.1 (insert k A)) q d at hne_jk
    change basisVec (colSpan M.1 (insert k A)) q d ≠ basisVec (colSpan M.1 (insert i A)) q d at hne_ki
    rcases zmod2_cases (basisVec (colSpan M.1 (insert i A)) q d) with h1 | h1 <;>
    rcases zmod2_cases (basisVec (colSpan M.1 (insert j A)) q d) with h2 | h2 <;>
    rcases zmod2_cases (basisVec (colSpan M.1 (insert k A)) q d) with h3 | h3 <;>
    first | exact hne_ij (h1.trans h2.symm) | exact hne_jk (h2.trans h3.symm) | exact hne_ki (h3.trans h1.symm)
  · by_cases h23eq : P2 = P3
    · exact h12eq (hpair_eq (hc1.trans hc2.symm) hm1 hm2 (by rw [h23eq]; exact h31) h12)
    · by_cases h31eq : P3 = P1
      · exact h23eq (hpair_eq (hc2.trans hc3.symm) hm2 hm3 (by rw [h31eq]; exact h12) h23)
      · exact matchPivot_no_six_cycle (hc1.trans hc3.symm) (hc3.trans hc2.symm) hm1 hm3 hm2 h31 h23 h12 h31eq h23eq h12eq

end

end C4aCapSet
