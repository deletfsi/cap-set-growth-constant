module
public import PlaneRows
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
variable {b : ℕ}
set_option maxHeartbeats 2000000
def mult (i : ℕ) := #[1,2,10,50,100].getD i 0
structure Blocks (b : ℕ) where
  row : ℕ → Face b
  slim : ∀ i, i < 5 → width i = 1 → (row i).2 = 0

def tailSpace (B : Blocks b) (X : Sub b) : ℕ → Sub b
  | 0 => X
  | n+1 => descend (B.row n) (tailSpace B X n)
def D (B : Blocks b) (X : Sub b) (i : ℕ) := digit (B.row i) (tailSpace B X i)
def encode (d : ℕ → ℕ) := d 0 + 2*d 1 + 10*d 2 + 50*d 3 + 100*d 4
def profile (B : Blocks b) (X : Sub b) := encode (D B X)

lemma slim_digit (a : Vec b) (X : Sub b) : digit (a,0) X < 2 := by
  simp [digit,digitOf,fire]
  split <;> decide

lemma digit_limit (B : Blocks b) (X : Sub b) (i : ℕ) (hi : i<5) :
    D B X i < (if width i = 1 then 2 else 5) := by
  unfold D
  split_ifs with hw
  · rw [show B.row i = ((B.row i).1,0) from Prod.ext rfl (B.slim i hi hw)]
    exact slim_digit _ _
  exact digit_small _ _

lemma encoding (d : ℕ → ℕ) (h : ∀ i, i<5 → d i < (if width i = 1 then 2 else 5)) :
    encode d < 200 ∧ ∀ i, i < 5 → idx (encode d) i = d i := by
  have a : d 0 < 2 := h 0 (by decide)
  have b' : d 1 < 5 := h 1 (by decide)
  have c : d 2 < 5 := h 2 (by decide)
  have d' : d 3 < 2 := h 3 (by decide)
  have e : d 4 < 2 := h 4 (by decide)
  unfold encode
  refine ⟨by omega,?_⟩
  intro i hi
  have val : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases val with rfl|rfl|rfl|rfl|rfl <;> simp only [idx] <;> omega

lemma profile_lt (B : Blocks b) (X : Sub b) : profile B X < 200 :=
  (encoding _ (digit_limit B X)).1
lemma profile_idx (B : Blocks b) (X : Sub b) (i : ℕ) (hi : i < 5) :
    idx (profile B X) i = D B X i := (encoding _ (digit_limit B X)).2 i hi

lemma tail_mono (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (j : ℕ) :
    tailSpace B X j ≤ tailSpace B Y j := by
  induction j with
  | zero => exact h
  | succ j ih => exact down_mono _ ih
lemma tail_meet (B : Blocks b) (X Y : Sub b) (j : ℕ) :
    tailSpace B (X ⊓ Y) j = tailSpace B X j ⊓ tailSpace B Y j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tailSpace,ih,down_meet]; rfl
lemma shift_grade (B : Blocks b) (X : Sub b) (j : ℕ) :
    rk (tailSpace B X (j+1)) + grade (D B X j) = rk (tailSpace B X j) :=
  grade_drop _ _
lemma dim_grade (d : ℕ) :
    (match d with | 0 => 0 | 4 => 2 | _ => 1 : ℕ) = grade d := by
  unfold grade; split <;> simp_all
lemma rank_total (B : Blocks b) (X : Sub b) :
    rk (tailSpace B X 5) + Table.rank (profile B X) = rk X := by
  have a : rk (tailSpace B X 1) + grade (D B X 0) = rk X := shift_grade B X 0
  have c := shift_grade B X 1
  have d := shift_grade B X 2
  have e := shift_grade B X 3
  have f := shift_grade B X 4
  simp only [Nat.reduceAdd] at c d e f
  unfold Table.rank
  have h (i : ℕ) (hi : i < 5) : dim (profile B X) i = grade (D B X i) := by
    unfold dim; rw [profile_idx _ _ i hi]; exact dim_grade _
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  omega

def subD (a c : ℕ) := ∀ t : Fin 3, lit a t = true → lit c t = true
instance (a c : ℕ) : Decidable (subD a c) := by unfold subD; infer_instance

lemma local_order : ∀ a c : Fin 5, subD a.val c.val →
    grade a.val ≤ grade c.val ∧ (a.val ≠ c.val → grade a.val < grade c.val) := by decide +kernel

lemma subD_mono (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (i : ℕ) : subD (D B X i) (D B Y i) := by
  intro t
  unfold D
  rw [light,light]
  exact fire_mono (tail_mono B h i)
lemma order_grade (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (i : ℕ) :
    grade (D B X i) ≤ grade (D B Y i) ∧
      (D B X i ≠ D B Y i → grade (D B X i) < grade (D B Y i)) :=
  local_order ⟨_,digit_small _ _⟩ ⟨_,digit_small _ _⟩ (subD_mono B h i)

lemma tail_gap (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (i : ℕ) :
    rk (tailSpace B Y i) + rk X ≤ rk (tailSpace B X i) + rk Y := by
  induction i with
  | zero => simp [tailSpace,add_comm]
  | succ i ih =>
    have := (order_grade B h i).1
    have a := shift_grade B X i
    have c := shift_grade B Y i
    omega
lemma congr_tail (B : Blocks b) {X Y : Sub b} (j i : ℕ) (hji : j ≤ i)
    (h : tailSpace B X j = tailSpace B Y j) : tailSpace B X i = tailSpace B Y i := by
  induction i,hji using Nat.le_induction with
  | base => exact h
  | succ i _ ih => rw [tailSpace,tailSpace,ih]

lemma unique_jump (B : Blocks b) {X Y : Sub b} (h : X ≤ Y) (hr : rk Y ≤ rk X+1)
    (i : ℕ) (hi : D B X i ≠ D B Y i) :
    grade (D B Y i) = grade (D B X i)+1 ∧ ∀ j, i ≠ j → D B X j = D B Y j := by
  have after (t : ℕ) (ht : D B X t ≠ D B Y t) :
      grade (D B Y t) = grade (D B X t)+1 ∧ ∀ j, t < j → D B X j = D B Y j := by
    have e := (order_grade B h t).2 ht
    have g := tail_gap B h t
    have a := shift_grade B X t
    have c := shift_grade B Y t
    have u := tail_mono B h (t+1)
    have l := rk_le u
    refine ⟨by omega,?_⟩
    intro j hj
    unfold D
    rw [congr_tail B (t+1) j hj (rk_eq_sub u (by omega))]
  refine ⟨(after i hi).1, ?_⟩
  intro j hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact (after i hi).2 j hlt
  by_contra hn
  exact hi ((after j hn).2 i hlt)

lemma equal_before (B : Blocks b) {X Y : Sub b} (i : ℕ) (he : ∀ j, j < i → D B X j = D B Y j) :
    rk (tailSpace B Y i) + rk X = rk (tailSpace B X i) + rk Y := by
  induction i with
  | zero => simp [tailSpace,add_comm]
  | succ i ih =>
    have h := ih (fun j hj => he j (by omega))
    have a := shift_grade B X i
    have c := shift_grade B Y i
    rw [he i (by omega)] at a
    omega
end
end C4aCapSet.Flag
