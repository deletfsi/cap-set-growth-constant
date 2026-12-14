module
public import RankSquare
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

lemma common_probe : ∀ d e f : Fin 5, subD d e → subD d f → d ≠ e → d ≠ f →
    ∃ t : Fin 3, lit d t = false ∧ lit e t = true ∧ lit f t = true := by decide +kernel

variable {B : Blocks b} {X Z Y U V R W K : Sub b} {u v w : ℕ}

lemma tail_cover (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1) {i : ℕ}
    (j : D B X i ≠ D B U i) (s : subD (D B Z i) (D B X i)) :
    tailSpace B Z i ≤ tailSpace B X i := by
  obtain ⟨t,tf,tt,_⟩ := common_probe ⟨_,digit_small _ _⟩ ⟨_,digit_small _ _⟩
    ⟨_,digit_small _ _⟩ (subD_mono B a i) (subD_mono B a i)
      (fun h => j (congrArg Fin.val h)) (fun h => j (congrArg Fin.val h))
  change lit (D B X i) t = false at tf
  change lit (D B U i) t = true at tt
  have tz : lit (D B Z i) t = false := by
    cases h : lit (D B Z i) t with
    | false => rfl
    | true => exact absurd (s t h) (by simp [tf])
  simp only [D,light,fire_on,fire_off] at tf tt tz
  have h := cut_rank tt
  have g := tail_gap B a i
  have e : tailSpace B X i = cut (probe (B.row i) t) (tailSpace B U i) :=
    rk_eq_sub (le_inf (tail_mono B a i) (fun x hx => tf x hx)) (by omega)
  rw [e]
  exact le_inf (tail_mono B c i) (fun x hx => tz x hx)

lemma d_eq (e : profile B X = profile B Z) (i : ℕ) (hi : i<5) : D B X i = D B Z i := by
  rw [← profile_idx _ _ _ hi,← profile_idx _ _ _ hi,e]

lemma cover_equal (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1) (rz : rk X = rk Z)
    {i : ℕ} (hi : i < 5) (j : D B X i ≠ D B U i) (e : profile B X = profile B Z) :
    tailSpace B Z i = tailSpace B X i := by
  have h := equal_before (X:=X) (Y:=Z) B i (fun k hk => d_eq e k (by omega))
  exact rk_eq_sub (tail_cover a c r j (by rw [d_eq e i hi]; exact fun _ q => q)) (by omega)

lemma cover_strict (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1)
    (hz : rk Z = rk K + 1) (meet : X ⊓ Z = K) (j : Jump B X U u)
    (s : subD (D B Z (block u)) (D B X (block u))) :
    ∃ i, i < block u ∧ D B K i ≠ D B Z i := by
  have h := tail_cover a c r j.localStep.2.1 s
  have e : tailSpace B K (block u) = tailSpace B Z (block u) := by
    rw [← meet,tail_meet,inf_eq_right.mpr h]
  by_contra! hf
  have g := equal_before B (block u) hf
  rw [e] at g
  omega

lemma reveal (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1)
    (hz : rk Z = rk K + 1) (meet : X ⊓ Z = K) (j : Jump B X U u) :
    ∃ z, Jump B K Z z := by
  have kx : K ≤ X := meet ▸ inf_le_left
  have kz : K ≤ Z := meet ▸ inf_le_right
  by_cases h : D B K (block u) ≠ D B Z (block u)
  · exact jump_of_diff B kz hz.le _ j.inside h
  obtain ⟨i,hi,hne⟩ := cover_strict a c r hz meet j (by rw [← not_ne_iff.mp h]; exact subD_mono B kx _)
  exact jump_of_diff B kz hz.le i (hi.trans j.inside) hne

lemma repeated_later (a : X ≤ U) (c : Z ≤ U) (r : rk U ≤ rk X+1)
    (hz : rk Z = rk K + 1) (meet : X ⊓ Z = K) (j : Jump B X U u)
    {x : ℕ} (jx : Jump B K X x) (jz : Jump B K Z x) : block x < block u := by
  have he := jx.up.trans jz.up.symm
  obtain ⟨i,hi,hne⟩ := cover_strict a c r hz meet j (by rw [d_eq he _ j.inside]; exact fun _ t => t)
  have : block x = i := by by_contra h; exact hne (jz.rest i h)
  omega

end
end C4aCapSet.Flag
