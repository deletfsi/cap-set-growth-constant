module
public import CutMass
public import FlagGraph
@[expose] public section
namespace C4aCapSet.Flag
open scoped Classical
noncomputable section
variable {b : ℕ}
set_option maxHeartbeats 900000

lemma binary_eq (x : ZMod 2) : x + x = 0 := by revert x; decide
lemma rk_eq_sub {X Y : Sub b} (h : X ≤ Y) (e : rk Y ≤ rk X) : X = Y := by
  have hc : Fintype.card Y ≤ Fintype.card X := by
    rw [card_subspace_eq_two_pow_pivotRows Y, card_subspace_eq_two_pow_pivotRows X]
    exact Nat.pow_le_pow_right (by decide) e
  let f : X → Y := fun x => ⟨x.val,h x.property⟩
  have hf : Function.Injective f := fun u v he => Subtype.ext (congrArg (fun z : Y => z.val) he)
  have hsur := Fintype.bijective_iff_injective_and_card f
  have hbb : Function.Bijective f := hsur.mpr ⟨hf,le_antisymm (Fintype.card_le_of_injective _ hf) hc⟩
  refine le_antisymm h ?_
  intro y hy
  obtain ⟨x,hx⟩ := hbb.2 ⟨y,hy⟩
  exact (show x.val = y from congrArg Subtype.val hx) ▸ x.property

lemma rk_le {X Y : Sub b} (h : X ≤ Y) : rk X ≤ rk Y := Finset.card_le_card (pivotRows_mono h)
lemma cut_id {a : Vec b} {X : Sub b} (h : a ∈ perpSubspace X) : cut a X = X :=
  inf_eq_left.mpr fun v hv => h v hv

lemma cut_in {a v : Vec b} {X : Sub b} (h : v ∈ X) (hv : dotProduct a v = 0) :
    v ∈ cut a X := ⟨h,hv⟩
lemma act_wit {a : Vec b} {X : Sub b} (h : a ∉ perpSubspace X) : ∃ x ∈ X, dotProduct a x = 1 := by
  obtain ⟨x,hx,he⟩ := exists_affine_lift X 0 h 1
  exact ⟨x,hx,by simpa using he⟩
lemma act_lift {a c v : Vec b} {X : Sub b} (hv : v ∈ X) (h : dotProduct a v = 1)
    (hc : c ∈ perpSubspace (cut a X)) (x : Vec b) (hx : x ∈ X) :
    dotProduct c x = dotProduct a x * dotProduct c v := by
  have hm : x - dotProduct a x • v ∈ cut a X := cut_in (X.sub_mem hx (X.smul_mem _ hv))
    (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul,h,mul_one,sub_self])
  have he : dotProduct c (x - dotProduct a x • v) = 0 := hc _ hm
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at he
  exact he

def fire (X : Sub b) (a : Vec b) : Bool := decide (a ∉ perpSubspace X)
@[simp] lemma fire_on (X : Sub b) (a : Vec b) : fire X a = true ↔ a ∉ perpSubspace X := by simp [fire]
@[simp] lemma fire_off (X : Sub b) (a : Vec b) : fire X a = false ↔ a ∈ perpSubspace X := by simp [fire]
lemma fire_mono {a : Vec b} {X Y : Sub b} (h : X ≤ Y) (f : fire X a = true) : fire Y a = true :=
  (fire_on ..).mpr fun ha => (fire_on ..).mp f (flat_down h ha)
lemma cut_num (X : Sub b) (a : Vec b) : rk (cut a X) + (fire X a).toNat = rk X := by
  cases h : fire X a with
  | true => exact cut_rank ((fire_on ..).mp h)
  | false => rw [cut_id ((fire_off ..).mp h)]; rfl

abbrev Face (b : ℕ) := Vec b × Vec b
def digitOf (f g r : Bool) : ℕ :=
  if f then (if g then 4 else if r then 3 else 1) else (if g then 2 else 0)
def digit (A : Face b) (X : Sub b) :=
  digitOf (fire X A.1) (fire (cut A.1 X) A.2) (fire X A.2)
def descend (A : Face b) (X : Sub b) := cut A.2 (cut A.1 X)
def grade (d : ℕ) := if d = 4 then 2 else if d = 0 then 0 else 1
def probe (A : Face b) (t : Fin 3) : Vec b := if t.val = 0 then A.1 else if t.val = 1 then A.2 else A.1 + A.2
def lit (d : ℕ) (t : Fin 3) : Bool :=
  if t.val = 0 then d == 1 || d == 3 || d == 4 else
  if t.val = 1 then d == 2 || d == 3 || d == 4 else d == 1 || d == 2 || d == 4

lemma grade_drop (A : Face b) (X : Sub b) : rk (descend A X) + grade (digit A X) = rk X := by
  have h := cut_num X A.1
  have k := cut_num (cut A.1 X) A.2
  unfold descend digit
  cases ha : fire X A.1 <;> cases hb : fire (cut A.1 X) A.2 <;>
    cases hc : fire X A.2 <;> simp [ha,hb,digitOf,grade] at * <;> omega

lemma digit_small (A : Face b) (X : Sub b) : digit A X < 5 := by
  unfold digit digitOf; split_ifs <;> decide

lemma light (A : Face b) (X : Sub b) (t : Fin 3) :
    lit (digit A X) t = fire X (probe A t) := by
  obtain ⟨a,c⟩ := A
  have hh : fire X (a+c) =
      if fire X a then (if fire (cut a X) c then true else !(fire X c)) else fire X c := by
    by_cases hx : a ∈ perpSubspace X
    · have he : (a+c) ∈ perpSubspace X ↔ c ∈ perpSubspace X := by
        simp only [mem_perpSubspace_iff,add_dotProduct]
        exact ⟨fun h x hm => by simpa [hx x hm] using h x hm,
          fun h x hm => by rw [hx _ hm,h _ hm,add_zero]⟩
      simp [fire,hx,he]
    have ha := (fire_on ..).mpr hx
    rw [ha,ite_eq_left rfl]
    by_cases hh : c ∈ perpSubspace (cut a X)
    · obtain ⟨v,hv,hav⟩ := act_wit hx
      rw [(fire_off ..).mpr hh]
      have he : c ∈ perpSubspace X ↔ dotProduct c v = 0 :=
        ⟨fun z => z v hv, fun z x h => by rw [act_lift hv hav hh _ h,z,mul_zero]⟩
      have hf : a+c ∈ perpSubspace X ↔ dotProduct c v = 1 := by
        constructor
        · intro u
          have h : dotProduct (a+c) v = 0 := u v hv
          rw [add_dotProduct,hav] at h
          rcases zmod2_cases (dotProduct c v) with h0|h0
          · rw [h0,add_zero] at h; contradiction
          exact h0
        · intro h x hx'
          rw [add_dotProduct,act_lift hv hav hh x hx',h,mul_one,binary_eq]
      rcases zmod2_cases (dotProduct c v) with h|h <;> simp [fire,he,hf,h]
    · rw [(fire_on ..).mpr hh,ite_eq_left rfl,fire_on]
      intro h
      apply hh
      intro x hx'
      have he : dotProduct (a+c) x = 0 := h x hx'.1
      rw [add_dotProduct,show dotProduct a x = 0 from hx'.2,zero_add] at he
      exact he
  have he : fire (cut a X) c = true → fire X c = true := fire_mono inf_le_left
  have hf : fire X a = false → fire (cut a X) c = fire X c :=
    fun h => by rw [cut_id ((fire_off ..).mp h)]
  unfold digit probe
  fin_cases t <;> simp only [Fin.zero_eta, Fin.isValue, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, one_ne_zero, ↓reduceIte] <;>
    cases hp : fire X a <;> cases hq : fire (cut a X) c <;> cases hr : fire X c <;>
    first | rfl | simp_all [lit,digitOf]

lemma down_mono (A : Face b) {X Y : Sub b} (h : X ≤ Y) : descend A X ≤ descend A Y :=
  cut_mono _ (cut_mono _ h)
lemma down_meet (A : Face b) (X Y : Sub b) : descend A (X ⊓ Y) = descend A X ⊓ descend A Y := by
  unfold descend; rw [cut_meet,cut_meet]

end
end C4aCapSet.Flag
