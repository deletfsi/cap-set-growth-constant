module
public import FlagJump
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
def av (g : Ω → ℝ) : ℝ := (∑ i, g i) / Fintype.card Ω
lemma av_ext {f g : Ω → ℝ} (he : ∀ a, f a = g a) : av f = av g := congrArg av (funext he)
lemma av_mul (g : Ω → ℝ) (d : ℝ) : av (fun w => g w * d) = av g * d := by
  unfold av; rw [← Finset.sum_mul]; ring
lemma av_prod (g : Ω × Θ → ℝ) : av g = av (fun w => av (fun z => g (w,z))) := by
  unfold av
  rw [Fintype.card_prod,Fintype.sum_prod_type]
  simp only [div_eq_mul_inv,← Finset.sum_mul,Nat.cast_mul,mul_inv]
  ring
lemma av_const [Nonempty Ω] (c : ℝ) : av (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [av,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn
lemma av_add (f g : Ω → ℝ) : av (fun x => f x + g x) = av f + av g := by
  unfold av
  rw [Finset.sum_add_distrib,add_div]

def idle (r : ℕ) := 2^(4-r)
def mix (r s : ℕ) (f : Bool → Bool → ℕ) : ℕ :=
  idle s * f false false + (idle r - idle s) * f false true + (16-idle r) * f true true
lemma idle_scaled {r : ℕ} (hr : r ≤ 4) : (idle r : ℝ) = 16 / 2^r := by
  unfold idle
  push_cast
  rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel hr]
  norm_num

lemma av_line {X Y : Sub b} (h : X ≤ Y) (hs : rk Y ≤ 4) (f : Bool → Bool → ℕ) :
    av (fun a => (f (fire X a) (fire Y a) : ℝ)) = (mix (rk X) (rk Y) f : ℝ) / 16 := by
  have hr := rk_le h
  have m : idle (rk Y) ≤ idle (rk X) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hr _)
  have n : idle (rk X) ≤ 16 := Nat.pow_le_pow_right (n:=2) (by decide) (show 4-rk X ≤ 4 by omega)
  let A := (f false false:ℝ)
  let C := (f false true:ℝ)
  let E := (f true true:ℝ)
  have val (a : Vec b) : (f (fire X a) (fire Y a) : ℝ) =
      E + (if a ∈ perpSubspace X then C-E else 0) + (if a ∈ perpSubspace Y then A-C else 0) := by
    by_cases hy : a ∈ perpSubspace Y
    · simp [fire,hy,flat_down h hy,A,C,E]
    by_cases hx : a ∈ perpSubspace X <;> simp [fire,hx,hy,C,E]
  have cn : (Fintype.card (Vec b) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold av mix
  simp_rw [val]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    tally_const,tally_const,tally_perp,tally_perp,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub m,Nat.cast_sub n,idle_scaled hs,idle_scaled (hr.trans hs)]
  unfold A C E
  push_cast
  field_simp
  ring

end
end C4aCapSet.Flag
