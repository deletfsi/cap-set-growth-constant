module
public import ProbeCover
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

variable {B : Blocks b} {X Z U K : Sub b} {u x z : ℕ}

lemma arc_from_jump (c : Z ≤ U) (j : Jump B X U u) (jx : Jump B K X x)
    (jz : Jump B K Z z) (m : hit (profile B X) u = true) (ne : x ≠ z) :
    arc (profile B K) x z = true := by
  have different : D B X (block z) ≠ D B Z (block z) := by
    intro h
    by_cases he : block x = block z
    · have hj := jx.localStep
      rw [he,h] at hj
      exact ne (congrArg Fin.val (small_uniq ⟨_,jz.inside⟩ ⟨_,digit_small _ _⟩
        ⟨_,digit_small _ _⟩ ⟨_,jx.small⟩ ⟨_,jz.small⟩ hj jz.localStep))
    exact jz.localStep.2.1 ((jx.rest _ he).trans h)
  have ord := order_grade B c (block z)
  have lt : grade (D B X (block z)) ≤ grade (D B Z (block z)) := by
    have st := jz.step
    by_cases he : block x = block z
    · have t := jx.step
      rw [he] at t
      omega
    rw [← jx.rest _ he]
    omega
  have eu : block u = block z := by
    by_contra h
    have e := j.rest _ h
    have nn := ord.2 (by rw [← e]; exact different.symm)
    rw [← e] at nn
    omega
  have hju := j.localStep
  rw [eu] at hju
  unfold arc
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,← jx.up]
  refine ⟨ne,?_⟩
  split_ifs with he
  · have st := jx.step
    rw [he] at st
    have e := hju.2.2.1.resolve_left (by
      intro h0
      rw [h0,show grade 0 = 0 by rfl] at st
      omega)
    rwa [← e]
  have hst := j.step
  rw [eu,← jx.rest _ he] at hst
  have hf : D B Z (block z) = D B U (block z) := by
    by_contra h
    have := ord.2 h
    have := jz.step
    omega
  rw [← jx.rest _ he,← hf] at hju
  have e : u = z := congrArg Fin.val (small_uniq ⟨_,jz.inside⟩ ⟨_,digit_small _ _⟩
      ⟨_,digit_small _ _⟩ ⟨_,j.small⟩ ⟨_,jz.small⟩ hju jz.localStep)
  rwa [← e]

def Link (p x z : ℕ) : Prop :=
  (x ≠ z → arc p x z = true) ∧
  (x = z → ∃ u, u < 9 ∧ block x < block u ∧ hit (rise p x) u = true)

lemma make_link (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1)
    (hz : rk Z = rk K + 1) (meet : X ⊓ Z = K) (j : Jump B X U u)
    (jx : Jump B K X x) (jz : Jump B K Z z) (m : hit (profile B X) u = true) :
    Link (profile B K) x z := by
  refine ⟨arc_from_jump c j jx jz m,?_⟩
  rintro rfl
  exact ⟨u,j.small,repeated_later a c r hz meet j jx jz,by rwa [← jx.up]⟩

lemma link_triangle {p x y z : ℕ} (hp : p < 200) (hr : Table.rank p ≤ 2)
    (hx : Key p x) (hy : Key p y) (hz : Key p z)
    (sx : rise p x < 200) (sy : rise p y < 200)
    (a : Link p x y) (c : Link p y z) (d : Link p z x) : x = y ∧ y = z := by
  by_cases e : x = y
  · subst y
    refine ⟨rfl,?_⟩
    by_contra h
    obtain ⟨u,hu,l,t⟩ := a.2 rfl
    exact no_repeated_key hp hr hx hz sx (c.1 h) (d.1 (Ne.symm h)) hu l t
  by_cases f : y = z
  · subst z
    obtain ⟨u,hu,l,t⟩ := c.2 rfl
    exact False.elim (no_repeated_key hp hr hy hx sy (d.1 (Ne.symm e)) (a.1 e) hu l t)
  by_cases g : z = x
  · subst z
    obtain ⟨u,hu,l,t⟩ := d.2 rfl
    exact False.elim (no_repeated_key hp hr hx hy sx (a.1 e) (c.1 f) hu l t)
  exact False.elim (no_three_keys hp hr hx hy hz (a.1 e) (c.1 f) (d.1 g))

end
end C4aCapSet.Flag
