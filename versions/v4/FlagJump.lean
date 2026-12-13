module
public import BlockProfile
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {b : ℕ}

def localJump (i d e x : ℕ) := block x = i ∧ d ≠ e ∧
    (d = 0 ∨ x = base i) ∧ e = (if d = 0 then x - base i + 1 else 4)
instance (i d e x : ℕ) : Decidable (localJump i d e x) := by unfold localJump; infer_instance
lemma small_jump : ∀ i : Fin 5, ∀ d e : Fin 5, d.val < (if width i = 1 then 2 else 5) →
    e.val < (if width i = 1 then 2 else 5) → subD d e → grade e = grade d + 1 → ∃ x : Fin 9, localJump i d e x := by decide +kernel
lemma small_uniq : ∀ i : Fin 5, ∀ d e : Fin 5, ∀ x y : Fin 9,
    localJump i d e x → localJump i d e y → x = y := by decide +kernel
lemma small_force : ∀ d e f : Fin 5,
    subD d e → subD d f → d ≠ e → d ≠ f → grade e = grade d + 1 →
      grade f = grade d + 1 → subD e f → e = f := by decide +kernel

structure Jump (B : Blocks b) (X Y : Sub b) (x : ℕ) : Prop where
  small : x < 9
  inside : block x < 5
  localStep : localJump (block x) (D B X (block x)) (D B Y (block x)) x
  rest : ∀ i, block x ≠ i → D B X i = D B Y i
  step : grade (D B Y (block x)) = grade (D B X (block x))+1
  key : Key (profile B X) x
  up : profile B Y = rise (profile B X) x

lemma encode_change (f g : ℕ → ℕ) {i : ℕ} (hi : i < 5)
    (hr : ∀ j, i ≠ j → f j = g j) (h : f i ≤ g i) :
    encode g = encode f + (g i - f i)*mult i := by
  have val : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  have h0 : mult 0 = 1 := rfl
  have h1 : mult 1 = 2 := rfl
  have h2 : mult 2 = 10 := rfl
  have h3 : mult 3 = 50 := rfl
  have h4 : mult 4 = 100 := rfl
  rcases val with rfl|rfl|rfl|rfl|rfl <;>
    simp only [encode,h0,h1,h2,h3,h4]
  all_goals
    have a := @hr 0
    have b' := @hr 1
    have c := @hr 2
    have d := @hr 3
    have e := @hr 4
    omega

lemma grade_five : ∀ d e : Fin 5, grade e.val = grade d.val + 1 → d.val ≤ e.val := by decide

lemma jump_of_diff (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (hr : rk Y ≤ rk X+1)
    (i : ℕ) (hi : i < 5) (hne : D B X i ≠ D B Y i) : ∃ x, Jump B X Y x := by
  have ⟨hstep,hrest⟩ := unique_jump B h hr i hne
  have hlim := digit_limit B X i hi
  have h1 : D B X i < 5 := digit_small _ _
  have h2 : D B Y i < 5 := digit_small _ _
  obtain ⟨x,hx⟩ := small_jump ⟨i,hi⟩ ⟨_,h1⟩ ⟨_,h2⟩ hlim (digit_limit B Y i hi) (subD_mono B h i) hstep
  change localJump i (D B X i) (D B Y i) x.val at hx
  obtain ⟨heq,_,hx',hnew⟩ := hx
  subst i
  refine ⟨x,x.isLt,hi,⟨rfl,hne,hx',hnew⟩,hrest,hstep,⟨x.isLt,?_⟩,?_⟩
  · have hd : grade (D B X (block x)) < width (block x) := by
      have he := digit_limit B Y (block x) hi
      have ws : width (block x) = 1 ∨ width (block x) = 2 := by unfold width; split <;> simp
      rcases ws with hw|hw <;> rw [hw] at he ⊢ <;> simp [grade] at hstep he ⊢ <;> split_ifs at * <;> omega
    unfold valid
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,beq_iff_eq]
    change dim (profile B X) (block x) < width (block x) ∧ _
    rw [show dim (profile B X) (block x) = grade (D B X (block x)) from by
       unfold dim; rw [profile_idx _ _ _ hi]; exact dim_grade _,profile_idx _ _ _ hi]
    exact ⟨hd,hx'⟩
  · have he := encode_change (D B X) (D B Y) hi hrest (grade_five ⟨_,h1⟩ ⟨_,h2⟩ hstep)
    unfold rise
    simp only [profile_idx _ _ _ hi,beq_iff_eq]
    rw [hnew] at he
    exact he

lemma jump_unique {B : Blocks b} {X Y : Sub b} {x y : ℕ} (h : Jump B X Y x) (g : Jump B X Y y) :
    x = y := by
  have hb : block y = block x := by
    by_contra ne
    exact h.localStep.2.1 (g.rest _ ne)
  have hu := g.localStep
  rw [hb] at hu
  exact congrArg Fin.val (small_uniq ⟨_,h.inside⟩ ⟨_,digit_small _ _⟩ ⟨_,digit_small _ _⟩
     ⟨_,h.small⟩ ⟨_,g.small⟩ h.localStep hu)

def passes (p q : ℕ) : Bool := (List.range 9).any fun x => hit p x && rise p x == q
def flagMatch (B : Blocks b) : Test b := fun X Y => passes (profile B X) (profile B Y) = true

lemma hit_geometry : ∀ p : Fin 200, ∀ x : Fin 9, hit p x = true →
    rise p x < 200 ∧ rise p x ≠ p ∧
      (∀ y : Fin 9, valid p y = true → rise p x = rise p y → x = y) := by
  decide +kernel

lemma matched_jump {B : Blocks b} {X Y : Sub b} (h : X ≤ Y) (hr : rk Y ≤ rk X+1) (m : flagMatch B X Y) :
    ∃ x, Jump B X Y x ∧ hit (profile B X) x = true := by
  obtain ⟨d,hd,t⟩ := List.any_eq_true.mp m
  have hd' := List.mem_range.mp hd
  have ⟨hh,he⟩ := Bool.and_eq_true_iff.mp t
  have eq := beq_iff_eq.mp he
  have hw := hit_geometry ⟨_,profile_lt B X⟩ ⟨_,hd'⟩ hh
  have hj : ∃ i, i < 5 ∧ D B X i ≠ D B Y i := by
    by_contra! hn
    apply hw.2.1
    refine eq.trans ?_
    change profile B Y = profile B X
    unfold profile encode
    rw [hn 0 (by decide), hn 1 (by decide),hn 2 (by decide),hn 3 (by decide),hn 4 (by decide)]
  obtain ⟨i,hi,ne⟩ := hj
  obtain ⟨x,hx⟩ := jump_of_diff B h hr i hi ne
  have heq : d = x := congrArg Fin.val (hw.2.2 ⟨x,hx.small⟩ hx.key.2 (eq.trans hx.up))
  exact ⟨x,hx,by rwa [← heq]⟩
end
end C4aCapSet.Flag
