module
public import FlagCore
@[expose] public section
namespace C4aCapSet.Flag
set_option maxHeartbeats 2000000
/- l is the residual rank deficit. t is the remaining prefix row budget. -/
noncomputable def survival : ℕ → ℕ → ℝ
  | 0, l => if l ≤ 3 then 1 else 0
  | t+1, l => if l ≤ 3 then 1 else
    (1 - 1 / 2^l) * survival t (l-1) + (1 / 2^(l+1)) * survival t l

noncomputable def potential (l : ℕ) : ℝ := (15/16) * (2:ℝ)^(l+1) / (2^(l+1)-1)
private theorem pot_three : potential 3 = 1 := by norm_num [potential]
private theorem pot_le {l : ℕ} (hl : 3 ≤ l) : potential l ≤ 1 := by
  have h : (16 : ℝ) ≤ 2^(l+1) := by
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ 2^(l+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold potential
  rw [div_le_iff₀ (by linarith)]
  linarith
private theorem pot_step {l : ℕ} (hl : 3 < l) :
    (1 - 1 / (2:ℝ)^l) * potential (l-1) + 1 / 2^(l+1) * potential l = potential l := by
  have h : (1:ℝ) < 2^l := one_lt_pow₀ (by norm_num) (by omega)
  unfold potential
  rw [show l-1+1=l by omega, pow_succ]
  have h0 : (2:ℝ)^l - 1 ≠ 0 := by linarith
  have h1 : (2:ℝ)^l * 2 - 1 ≠ 0 := by linarith
  field_simp
  ring
theorem finite_tail (t l : ℕ) (hl : 3 ≤ l) :
    potential l - 2^l / (2:ℝ)^t ≤ survival t l := by
  induction t generalizing l with
  | zero =>
    have ht := pot_le hl
    have ho : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
    rw [survival,pow_zero,div_one]
    split <;> linarith
  | succ t ih =>
    rw [survival]
    split
    · exact le_trans (sub_le_self _ (by positivity)) (pot_le hl)
    · have hp : 3 < l := by omega
      have h0 : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
      have h1 : (0:ℝ) ≤ 1 - 1 / (2:ℝ)^l := sub_nonneg.mpr
        ((div_le_iff₀ (by positivity)).mpr (by simpa using h0))
      have h2 : (2:ℝ)^l = 2^(l-1)*2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3 := add_le_add
        (mul_le_mul_of_nonneg_left (ih (l-1) (by omega)) h1)
        (mul_le_mul_of_nonneg_left (ih l hl) (by positivity : (0:ℝ) ≤ 1/2^(l+1)))
      refine le_trans (le_of_eq ?_) h3
      rw [mul_sub, mul_sub, sub_add_sub_comm, pot_step hp, pow_succ (2:ℝ) t, pow_succ (2:ℝ) l, h2]
      field_simp
      ring

theorem finite_survival {b l : ℕ} (hl : 3 ≤ l) (hb : l ≤ b) :
    (15:ℝ)/16 ≤ survival (2*b+2) l := by
  apply le_trans _ (finite_tail _ l hl)
  have hbudget : (2:ℝ)^(2*l+2) ≤ 2^(2*b+2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h : (1:ℝ) < 2^l := one_lt_pow₀ (by norm_num) (by omega)
  refine le_trans ?_ (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hbudget) (potential l))
  unfold potential
  rw [pow_succ, pow_add, pow_mul',show (2:ℝ) ^ 2 = 4 by norm_num]
  have h1 : 0 < (2:ℝ)^l * 2 - 1 := by linarith
  field_simp
  nlinarith [sq_nonneg ((2:ℝ)^l)]

noncomputable def windowDensity : ℝ := 90979456 / 268435456

def RowLaw (b : ℕ) : Prop := by
  classical
  exact ∃ (Ω : Type) (_inst : Fintype Ω) (E : Ω → Rule b),
    0 < Fintype.card Ω ∧ (∀ u, NoCycle (E u)) ∧
    ∀ (S : Finset (Fin b)) (i : Fin b), 3 ≤ S.card → i ∉ S →
      survival (2*b+2) S.card * windowDensity * (Fintype.card Ω : ℝ) ≤
        ((Finset.univ.filter fun u => E u S i).card : ℝ)

theorem local_of_row {b : ℕ} (hr : RowLaw b) : LocalCertificate b := by
  classical
  obtain ⟨Ω,inst,E,hΩ,hNo,h⟩ := hr
  refine ⟨Ω,inst,E,hΩ,hNo,?_⟩
  intro S i hS hi
  have hc : S.card ≤ b := by simpa using Finset.card_le_univ S
  have h1 := finite_survival hS hc
  have h2 : (15:ℝ)/16 * windowDensity * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter fun u => E u S i).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
      (by norm_num [windowDensity])) (by positivity)) (h S i hS hi)
  have h3 : (10661655:ℝ) * (Fintype.card Ω : ℝ) ≤
      33554432 * ((Finset.univ.filter fun u => E u S i).card : ℝ) := by
    unfold windowDensity at h2
    linarith only [h2]
  exact_mod_cast h3

theorem growth_of_row_law (h : ∀ b : ℕ, 7 ≤ b → RowLaw b) :
    (22296926 / 10000000 : ℝ) < capSetConstant :=
  (from_local fun b hb => local_of_row (h b hb)).2
#print axioms finite_survival
#print axioms growth_of_row_law
end C4aCapSet.Flag
