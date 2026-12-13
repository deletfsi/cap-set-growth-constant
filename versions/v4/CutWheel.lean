module
public import FlagPrefix
/- One extra random row. A simultaneous collision lives in a space of
   dimension at most two greater than the rank of the lower states. -/
@[expose] public section
namespace C4aCapSet.Flag
open scoped Classical
noncomputable section
abbrev Vec (b : ℕ) := Fin b → ZMod 2
abbrev Sub (b : ℕ) := Submodule (ZMod 2) (Vec b)
abbrev Test (b : ℕ) := Sub b → Sub b → Prop
variable {b l : ℕ}
def rk (X : Sub b) := (pivotRows X).card
def pair (l : ℕ) (X Y : Sub b) := X ≤ Y ∧ rk X = l ∧ rk Y = l+1
def WheelFree (l : ℕ) (E : Test b) : Prop :=
  ∀ W U V R : Sub b, rk W ≤ l+2 → U ≤ W → V ≤ W → R ≤ W →
    pair l (U ⊓ V) U → pair l (V ⊓ R) V → pair l (R ⊓ U) R →
    E (U ⊓ V) U → E (V ⊓ R) V → E (R ⊓ U) R → False

def cut (a : Vec b) (X : Sub b) : Sub b := X ⊓ LinearMap.ker (dotLin a)
def prepend (a : Vec b) (go stay : Test b) : Test b := fun X Y =>
  if a ∈ perpSubspace X then a ∈ perpSubspace Y ∧ stay X Y else go (cut a X) (cut a Y)

lemma flat_down {a : Vec b} {X Y : Sub b} (h : X ≤ Y) (ha : a ∈ perpSubspace Y) :
    a ∈ perpSubspace X := fun x hx => ha x (h hx)

lemma cut_mono (a : Vec b) {X Y : Sub b} (h : X ≤ Y) : cut a X ≤ cut a Y :=
  inf_le_inf_right _ h

lemma cut_meet (a : Vec b) (X Y : Sub b) : cut a (X ⊓ Y) = cut a X ⊓ cut a Y := by
  unfold cut
  calc
    _ = X ⊓ Y ⊓ (LinearMap.ker (dotLin a) ⊓ LinearMap.ker (dotLin a)) := by rw [inf_idem]
    _ = X ⊓ LinearMap.ker (dotLin a) ⊓ (Y ⊓ LinearMap.ker (dotLin a)) := by ac_rfl

lemma cut_rank {a : Vec b} {X : Sub b} (ha : a ∉ perpSubspace X) :
    rk (cut a X) + 1 = rk X := card_ker_hyperplane _ ha

lemma pair_cut {a : Vec b} {X Y : Sub b} (h : pair l X Y) (ha : a ∉ perpSubspace X) :
    pair (l-1) (cut a X) (cut a Y) := by
  have hy : a ∉ perpSubspace Y := fun hh => ha (flat_down h.1 hh)
  have h1 := cut_rank ha
  have h2 := cut_rank hy
  obtain ⟨hle,hx,hy'⟩ := h
  exact ⟨cut_mono a hle, by omega, by omega⟩

lemma wheel_prepend {go stay : Test b} (a : Vec b)
    (hg : WheelFree (l-1) go) (hs : WheelFree l stay) : WheelFree l (prepend a go stay) := by
  intro W U V R hw hu hv hr h1 h2 h3 e1 e2 e3
  unfold prepend at e1 e2 e3
  have f1 : a ∈ perpSubspace (U ⊓ V) → a ∈ perpSubspace (R ⊓ U) := by
    intro h
    rw [ite_eq_left h] at e1
    exact flat_down inf_le_right e1.1
  have f2 : a ∈ perpSubspace (V ⊓ R) → a ∈ perpSubspace (U ⊓ V) := by
    intro h
    rw [ite_eq_left h] at e2
    exact flat_down inf_le_right e2.1
  have f3 : a ∈ perpSubspace (R ⊓ U) → a ∈ perpSubspace (V ⊓ R) := by
    intro h
    rw [ite_eq_left h] at e3
    exact flat_down inf_le_right e3.1
  by_cases z1 : a ∈ perpSubspace (U ⊓ V)
  · rw [ite_eq_left z1] at e1
    rw [ite_eq_left (f1 z1)] at e3
    rw [ite_eq_left (f3 (f1 z1))] at e2
    exact hs W U V R hw hu hv hr h1 h2 h3 e1.2 e2.2 e3.2
  have z2 := mt f2 z1
  have z3 := mt f3 z2
  have zw : a ∉ perpSubspace W := fun h => z1 (flat_down (le_trans inf_le_left hu) h)
  rw [ite_eq_right z1] at e1
  rw [ite_eq_right z2] at e2
  rw [ite_eq_right z3] at e3
  have cr := cut_rank zw
  apply hg (cut a W) (cut a U) (cut a V) (cut a R) (by omega)
    (cut_mono a hu) (cut_mono a hv) (cut_mono a hr)
  · rw [← cut_meet]; exact pair_cut h1 z1
  · rw [← cut_meet]; exact pair_cut h2 z2
  · rw [← cut_meet]; exact pair_cut h3 z3
  · rwa [← cut_meet]
  · rwa [← cut_meet]
  · rwa [← cut_meet]

def frame (X : Finset (Fin b)) : Sub b := colSpan 1 X
lemma frame_rank (X : Finset (Fin b)) : rk (frame X) = X.card :=
  card_pivotRows_colSpan (M := 1) (fun _ _ h => by simpa using h) _
lemma frame_meet (X Y : Finset (Fin b)) : frame X ⊓ frame Y = frame (X ∩ Y) :=
  colSpan_inf_of_inj (M := 1) (fun _ _ h => by simpa using h) _ _
lemma frame_mono {X Y : Finset (Fin b)} (h : X ⊆ Y) : frame X ≤ frame Y := colSpan_mono _ h
def pull (E : ℕ → Test b) : Rule b := fun X i => 3 ≤ X.card ∧ E X.card (frame X) (frame (insert i X))

lemma pull_safe (E : ℕ → Test b) (h : ∀ l, 3 ≤ l → WheelFree l (E l)) : NoCycle (pull E) := by
  intro A i j k hi hj hk hij hjk hki u v w
  unfold pull at u v w
  rw [Finset.card_insert_of_notMem hj] at u
  rw [Finset.card_insert_of_notMem hk] at v
  rw [Finset.card_insert_of_notMem hi] at w
  let U := insert i (insert j A)
  let V := insert j (insert k A)
  let R := insert k (insert i A)
  let W := insert i (insert j (insert k A))
  have uv : U ∩ V = insert j A := by
    ext x; simp only [U,V,Finset.mem_inter,Finset.mem_insert]; grind
  have vr : V ∩ R = insert k A := by
    ext x; simp only [V,R,Finset.mem_inter,Finset.mem_insert]; grind
  have ru : R ∩ U = insert i A := by
    ext x; simp only [R,U,Finset.mem_inter,Finset.mem_insert]; grind
  have hu : U ⊆ W := by intro x hx; simp only [W,U,Finset.mem_insert] at *; tauto
  have hv : V ⊆ W := by intro x hx; simp only [W,V,Finset.mem_insert] at *; tauto
  have hr : R ⊆ W := by intro x hx; simp only [W,R,Finset.mem_insert] at *; tauto
  apply h _ u.1 (frame W) (frame U) (frame V) (frame R) _ (frame_mono hu) (frame_mono hv) (frame_mono hr)
  all_goals try simp only [frame_meet,uv,vr,ru]
  · exact ⟨frame_mono (Finset.subset_insert i _),by rw [frame_rank,Finset.card_insert_of_notMem hj],
      by simp [frame_rank,U,Finset.card_insert_of_notMem,hi,hj,hij]⟩
  · exact ⟨frame_mono (Finset.subset_insert j _),by rw [frame_rank,Finset.card_insert_of_notMem hk],
      by simp [frame_rank,V,Finset.card_insert_of_notMem,hj,hk,hjk]⟩
  · exact ⟨frame_mono (Finset.subset_insert k _),by rw [frame_rank,Finset.card_insert_of_notMem hi],
      by simp [frame_rank,R,Finset.card_insert_of_notMem,hk,hi,hki]⟩
  · exact u.2
  · exact v.2
  · exact w.2
  · simp [frame_rank,W,Finset.card_insert_of_notMem,hi,hj,hk,hij,hjk,hki.symm]

#print axioms wheel_prepend
#print axioms pull_safe
end
end C4aCapSet.Flag
