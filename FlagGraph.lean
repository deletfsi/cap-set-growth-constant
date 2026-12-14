module
public import FlagTable
@[expose] public section
namespace C4aCapSet.Flag.Table
set_option maxHeartbeats 2000000

/- For leading directions of three nonzero vectors summing to zero, if all
   first nonzero blocks coincide, their three directions must be distinct. -/
def DifferencePattern (a b c : ℕ) : Prop :=
  block a = block b → block a = block c → a ≠ b ∧ b ≠ c ∧ c ≠ a

theorem row_aux {p a : ℕ} (hp : p < 200) (ha : a < 9) (h : hit p a = true) :
    (selected p).length ≤ 2 ∧ ∀ b : ℕ, b < 9 → hit p b = true → block a = block b := by
  have g := List.all_eq_true.mp rows_ok p (List.mem_range.mpr hp)
  simp only [goodRow, Bool.and_eq_true, decide_eq_true_eq] at g
  have am : a ∈ selected p := List.mem_filter.mpr ⟨List.mem_range.mpr ha,h⟩
  have ag := List.all_eq_true.mp g.2 a am
  refine ⟨g.1.2,fun b hb e => ?_⟩
  simp only [Bool.and_eq_true] at ag
  have z := List.all_eq_true.mp ag.2 b
    (List.mem_filter.mpr ⟨List.mem_range.mpr hb,e⟩)
  exact beq_iff_eq.mp z

theorem no_difference {p a b c : ℕ} (hp : p < 200) (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (h : DifferencePattern a b c) (x : hit p a = true) (y : hit p b = true)
    (z : hit p c = true) : False := by
  obtain ⟨sz,g⟩ := row_aux hp ha x
  obtain ⟨ne1,ne2,ne3⟩ := h (g b hb y) (g c hc z)
  have a1 : a ∈ selected p := List.mem_filter.mpr ⟨List.mem_range.mpr ha,x⟩
  have b1 : b ∈ selected p := List.mem_filter.mpr ⟨List.mem_range.mpr hb,y⟩
  have c1 : c ∈ selected p := List.mem_filter.mpr ⟨List.mem_range.mpr hc,z⟩
  have ss : ({a,b,c} : Finset ℕ) ⊆ (selected p).toFinset := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [*]
  have lb := (Finset.card_le_card ss).trans (List.toFinset_card_le _)
  rw [Finset.card_insert_of_notMem (by simp [ne1,ne3.symm]), Finset.card_pair ne2] at lb
  omega

def Key (p x : ℕ) : Prop := x < 9 ∧ valid p x = true
theorem graph_aux {p x y : ℕ} (hp : p < 200) (hr : rank p ≤ 2)
    (hx : Key p x) (hy : Key p y) (h : arc p x y = true) :
    (arc p y x = true → block x = block y) ∧
    ∀ z, Key p z → arc p y z = true → arc p z x = true → False := by
  have g := List.all_eq_true.mp graphs_ok p (List.mem_range.mpr hp)
  unfold checkGraph at g
  rw [ite_eq_right (by omega)] at g
  have hm : ∀ u, Key p u → u ∈ directions.filter (valid p) :=
    fun u hu => List.mem_filter.mpr ⟨List.mem_range.mpr hu.1,hu.2⟩
  have gx := List.all_eq_true.mp g x (hm x hx)
  have gy := List.all_eq_true.mp gx y (hm y hy)
  simp only [h, Bool.not_true, Bool.false_or, Bool.and_eq_true] at gy
  constructor
  · intro h'
    have h0 := gy.1
    simpa [h'] using h0
  · intro z hz hyz hzx
    have g' := List.all_eq_true.mp gy.2 z (hm z hz)
    simp [hyz,hzx] at g'

theorem no_three_keys {p x y z : ℕ} (hp : p < 200) (hr : rank p ≤ 2)
    (hx : Key p x) (hy : Key p y) (hz : Key p z)
    (hxy : arc p x y = true) (hyz : arc p y z = true) (hzx : arc p z x = true) : False :=
  (graph_aux hp hr hx hy hxy).2 z hz hyz hzx

theorem no_repeated_key {p x y u : ℕ} (hp : p < 200) (hr : rank p ≤ 2)
    (hx : Key p x) (hy : Key p y) (hX : rise p x < 200)
    (hxy : arc p x y = true) (hyx : arc p y x = true)
    (hu : u < 9) (hlater : block x < block u) (hxu : hit (rise p x) u = true) : False := by
  have he := (graph_aux hp hr hx hy hxy).1 hyx
  have eq : hit (rise p x) (base (block y)) = true := by
    simp only [arc, Bool.and_eq_true, he, beq_self_eq_true, ↓reduceIte] at hxy
    exact hxy.2
  have heq : block (base (block y)) = block y ∧ base (block y) < 9 := by
    have hall : ∀ i : Fin 9, block (base (block i.val)) = block i.val ∧ base (block i.val) < 9 := by decide +kernel
    exact hall ⟨y,hy.1⟩
  have h := (row_aux hX hu hxu).2 _ heq.2 eq
  omega
#print axioms no_difference
#print axioms no_three_keys
#print axioms no_repeated_key
end C4aCapSet.Flag.Table
