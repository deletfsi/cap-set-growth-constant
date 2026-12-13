module
public import PlaneMass
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

def trim (i : ℕ) (A : Face b) : Face b := if width i = 1 then (A.1,0) else A
def weight (i : ℕ) : ℕ := if width i = 1 then 16 else 512
def branch (i r s : ℕ) (F : ℕ → ℕ → ℕ) : ℕ :=
  if width i = 1 then mix r s (fun x y => F x.toNat y.toNat) else doubleMass r s F
lemma slim_read (a : Vec b) (X : Sub b) : digit (a,0) X = (fire X a).toNat := by
  have z (U : Sub b) : fire U 0 = false := (fire_off ..).mpr (zero_mem _)
  change digitOf _ (fire _ 0) (fire _ 0) = _
  rw [z,z]
  cases h : fire X a <;> rfl
lemma av_branch (i : ℕ) {X Y : Sub b} (h : X ≤ Y) (hs : rk Y ≤ 4) (F : ℕ → ℕ → ℕ) :
    av (fun A : Face b => (F (digit (trim i A) X) (digit (trim i A) Y) : ℝ)) =
    (branch i (rk X) (rk Y) F : ℝ) / weight i := by
  unfold trim branch weight
  by_cases e : width i = 1
  · simp only [e,↓reduceIte,slim_read]
    rw [av_prod]
    simp only [av_const,Nat.cast_ofNat]
    exact av_line h hs (fun x y => F x.toNat y.toNat)
  simp only [e,↓reduceIte,Nat.cast_ofNat]
  exact av_face h hs F

def den : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,i => weight i * den n (i+1)

def hitCount : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,p,q => (passes p q).toNat
  | n+1,i,r,s,p,q => branch i r s fun d e =>
      hitCount n (i+1) (r-grade d) (s-grade e) (p+mult i*d) (q+mult i*e)

def expected : ℕ → ℕ → Sub b → Sub b → ℕ → ℕ → ℝ
  | 0,_,_,_,p,q => ((passes p q).toNat : ℝ)
  | n+1,i,X,Y,p,q => av fun A : Face b =>
      expected n (i+1) (descend (trim i A) X) (descend (trim i A) Y)
        (p+mult i*digit (trim i A) X) (q+mult i*digit (trim i A) Y)

lemma expected_eq (n i : ℕ) {X Y : Sub b} (h : X ≤ Y) (hs : rk Y ≤ 4) (p q : ℕ) :
    expected n i X Y p q = (hitCount n i (rk X) (rk Y) p q : ℝ) / den n i := by
  induction n generalizing i X Y p q with
  | zero => simp [expected,hitCount,den]
  | succ n ih =>
    let F := fun d e => hitCount n (i+1) (rk X-grade d) (rk Y-grade e) (p+mult i*d) (q+mult i*e)
    rw [expected,hitCount,den,Nat.cast_mul]
    trans av (fun A : Face b =>
        (F (digit (trim i A) X) (digit (trim i A) Y) : ℝ) * (den n (i+1) : ℝ)⁻¹)
    · apply av_ext
      intro A
      have hx := grade_drop (trim i A) X
      have hy := grade_drop (trim i A) Y
      have dy : rk (descend (trim i A) Y) ≤ 4 := by omega
      rw [ih _ (down_mono _ h) dy,div_eq_mul_inv]
      unfold F
      rw [show rk X-grade (digit (trim i A) X) = rk (descend (trim i A) X) by omega,
          show rk Y-grade (digit (trim i A) Y) = rk (descend (trim i A) Y) by omega]
    rw [av_mul,av_branch i h hs F]
    change _ = (branch i (rk X) (rk Y) F : ℝ) / _
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv, mul_assoc]

end
end C4aCapSet.Flag
