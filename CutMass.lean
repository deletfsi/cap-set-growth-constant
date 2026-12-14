module
public import CutWheel

@[expose] public section
namespace C4aCapSet.Flag
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {b l : ℕ} {Ω : Type} [Fintype Ω]

def tally (P : Ω → Prop) : ℝ := ∑ w, if P w then (1:ℝ) else 0

lemma tally_card (P : Ω → Prop) :
    tally P = ((Finset.univ.filter P).card : ℝ) := by
  unfold tally
  rw [← Finset.sum_filter]
  simp

lemma tally_const (P : Ω → Prop) (c : ℝ) :
    (∑ w, if P w then c else 0) = tally P * c := by
  unfold tally
  rw [Finset.sum_mul]
  simp

lemma tally_prod {Θ : Type} [Fintype Θ] (p : Θ → Ω → Prop) :
    tally (fun u : Θ × Ω => p u.1 u.2) = ∑ a, tally (p a) := by
  simp only [tally,Fintype.sum_prod_type]

lemma tally_complement (p : Ω → Prop) : tally (fun w => ¬ p w) = Fintype.card Ω - tally p := by
  rw [eq_sub_iff_add_eq, tally, tally, ← Finset.sum_add_distrib]
  trans ∑ _w : Ω, (1:ℝ)
  · apply Finset.sum_congr rfl; intro w _; by_cases h : p w <;> simp [h]
  · simp

lemma tally_perp (X : Sub b) : tally (fun a => a ∈ perpSubspace X) =
    (Fintype.card (Vec b) : ℝ) / 2 ^ rk X := by
  have hc : rk X ≤ b := by simpa [rk] using Finset.card_le_univ (pivotRows X)
  have h : (Finset.univ.filter (fun a => a ∈ perpSubspace X)).card = 2 ^ (b - rk X) := by
    rw [← Fintype.card_subtype]
    exact card_perpSubspace X
  rw [tally_card, h]
  have hv : Fintype.card (Vec b) = 2^b := by simp [Vec, Fintype.card_pi, ZMod.card]
  rw [hv]
  push_cast
  rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hc]

def quality (l : ℕ) (c : ℝ) (E : Ω → Test b) : Prop :=
  ∀ (X Y : Sub b), pair l X Y → c * (Fintype.card Ω : ℝ) ≤ tally (fun w => E w X Y)

lemma mass_prepend {go stay : Ω → Test b} {g s : ℝ}
    (hg : quality (l-1) g go) (hs : quality l s stay) :
    quality l ((1 - 1 / (2:ℝ)^l)*g + (1 / (2:ℝ)^(l+1))*s)
      (fun w : Vec b × Ω => prepend w.1 (go w.2) (stay w.2)) := by
  intro X Y h
  let c := (Fintype.card Ω : ℝ)
  let z : Vec b → ℝ := fun a => (if a ∉ perpSubspace X then g*c else 0) +
      (if a ∈ perpSubspace Y then s*c else 0)
  have hz : (∑ a, z a) = ((1 - 1 / (2:ℝ)^l)*g + (1 / (2:ℝ)^(l+1))*s) *
      (Fintype.card (Vec b × Ω) : ℝ) := by
    unfold z
    rw [Finset.sum_add_distrib, tally_const, show (∑ a, if a ∉ perpSubspace X then g * c else 0) = tally (fun a => a ∉ perpSubspace X) * (g*c) by convert tally_const (fun a => a ∉ perpSubspace X) (g*c),
      tally_complement (fun a => a ∈ perpSubspace X), tally_perp, tally_perp, h.2.1, h.2.2, Fintype.card_prod]
    dsimp only [c]
    push_cast
    ring
  rw [← hz]
  have hprod := tally_prod (fun a : Vec b => fun w : Ω => prepend a (go w) (stay w) X Y)
  refine le_trans ?_ hprod.ge
  apply Finset.sum_le_sum
  intro a _
  by_cases hx : a ∈ perpSubspace X
  · by_cases hy : a ∈ perpSubspace Y
    · simpa [z,hx,hy,prepend,c] using hs X Y h
    · simp [z,hx,hy,prepend,tally]
  · have hy : a ∉ perpSubspace Y := fun hw => hx (flat_down h.1 hw)
    simpa [z,hx,hy,prepend,c] using hg _ _ (pair_cut h hx)

def Window (b : ℕ) : Prop :=
  ∃ (Ω : Type) (_inst : Fintype Ω) (E : Ω → Test b),
    0 < Fintype.card Ω ∧ (∀ u, WheelFree 3 (E u)) ∧ quality 3 windowDensity E

def Sampler (b t : ℕ) : Prop :=
  ∃ (Ω : Type) (_inst : Fintype Ω) (E : Ω → ℕ → Test b),
    0 < Fintype.card Ω ∧ (∀ u l, 3 ≤ l → WheelFree l (E u l)) ∧
    ∀ l, 3 ≤ l → quality l (survival t l * windowDensity) (fun u => E u l)

lemma sampler_build (h : Window b) (t : ℕ) : Sampler b t := by
  obtain ⟨Ω,inst,E,hΩ,hs,hq⟩ := h
  induction t with
  | zero =>
    let T : Ω → ℕ → Test b := fun w l => if l = 3 then E w else fun _ _ => False
    refine ⟨Ω,inst,T,hΩ,?_,?_⟩
    · intro w l hl
      by_cases he : l=3
      · subst l; simpa [T] using hs w
      · simp [T,he,WheelFree]
    · intro l hl
      by_cases he : l=3
      · subst l; simpa [T,survival] using hq
      · have hh : ¬ l ≤ 3 := by omega
        simp [T,he,survival,hh,quality,tally]
  | succ t ih =>
    obtain ⟨Θ,inst',S,hΘ,hf,hb⟩ := ih
    let T : Vec b × Θ → ℕ → Test b := fun u l =>
        if l ≤ 3 then S u.2 l else prepend u.1 (S u.2 (l-1)) (S u.2 l)
    refine ⟨Vec b × Θ,inferInstance,T,?_,?_,?_⟩
    · rw [Fintype.card_prod]
      exact Nat.mul_pos Fintype.card_pos hΘ
    · intro u l hl
      by_cases he : l ≤ 3
      · simpa [T,he] using hf u.2 l hl
      · simpa [T,he] using wheel_prepend u.1 (hf u.2 (l-1) (by omega)) (hf u.2 l hl)
    · intro l hl
      by_cases he : l ≤ 3
      · have eq : l = 3 := by omega
        subst l
        have hs3 : survival t 3 = 1 := by cases t <;> simp [survival]
        intro X Y hp
        have e := hb 3 (by omega) X Y hp
        rw [hs3, one_mul] at e
        have hprod := tally_prod (fun _ : Vec b => fun w : Θ => S w 3 X Y)
        simp only [T,le_refl,↓reduceIte,survival,one_mul,Fintype.card_prod,Nat.cast_mul]
        refine le_trans ?_ hprod.ge
        rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_left_comm]
        exact mul_le_mul_of_nonneg_left e (by positivity)
      · have hstep := mass_prepend (hb (l-1) (by omega)) (hb l hl)
        simp only [T, he, ↓reduceIte]
        rw [survival,ite_eq_right he,add_mul,mul_assoc,mul_assoc]
        exact hstep

theorem row_from_window (h : Window b) : RowLaw b := by
  obtain ⟨Ω,inst,E,hΩ,hs,hq⟩ := sampler_build h (2*b+2)
  refine ⟨Ω,inst,fun w => pull (E w), hΩ,fun w => pull_safe _ (hs w),?_⟩
  intro S i hS hi
  have hp : pair S.card (frame S) (frame (insert i S)) :=
    ⟨frame_mono (Finset.subset_insert _ _),frame_rank _, by rw [frame_rank,Finset.card_insert_of_notMem hi]⟩
  have hhit := hq _ hS _ _ hp
  rw [tally_card] at hhit
  simpa [pull,hS] using hhit

theorem window_suffices (h : ∀ b : ℕ, 7 ≤ b → Window b) :
    (22296926 / 10000000 : ℝ) < capSetConstant :=
  growth_of_row_law (fun b hb => row_from_window (h b hb))

#print axioms mass_prepend
#print axioms row_from_window
#print axioms window_suffices
end
end C4aCapSet.Flag
