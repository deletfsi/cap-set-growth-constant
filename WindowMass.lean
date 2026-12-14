module
public import MassValue
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

abbrev Sample (b : ℕ) := Face b × Face b × Face b × Face b × Face b
def takeRow (u : Sample b) (i : ℕ) : Face b :=
  match i with
  | 0 => u.1
  | 1 => u.2.1
  | 2 => u.2.2.1
  | 3 => u.2.2.2.1
  | _ => u.2.2.2.2

def packRows (u : Sample b) : Blocks b :=
  ⟨fun i => trim i (takeRow u i),fun i _ h => by simp [trim,h]⟩

lemma av_join {Ω : Type} [Fintype Ω] (f : Face b × Ω → ℝ) :
    av f = av (fun w => av (fun z => f (w,z))) := av_prod f

lemma av_match (X Y : Sub b) :
    av (fun u : Sample b =>
       ((passes (profile (packRows u) X) (profile (packRows u) Y)).toNat : ℝ)) =
       expected 5 0 X Y 0 0 := by
  have h0 : mult 0 = 1 := rfl
  simp only [expected,h0,one_mul,zero_add,av_join]
  rfl

lemma window_quality :
    quality 3 windowDensity (fun u : Sample b => flagMatch (packRows u)) := by
  intro X Y h
  have e := av_match X Y
  rw [expected_eq _ _ h.1 (by rw [h.2.2]) 0 0,h.2.1,h.2.2] at e
  have hn : (Fintype.card (Sample b) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (hitCount 5 0 3 4 0 0 : ℝ) / den 5 0 = windowDensity := by
    rw [exact_count,exact_den]
    norm_num [windowDensity]
  rw [hh,av,div_eq_iff hn] at e
  apply le_of_eq
  rw [← e,tally]
  apply Finset.sum_congr rfl
  intro w _
  unfold flagMatch
  cases ht : passes (profile (packRows w) X) (profile (packRows w) Y) <;> simp [ht]

end
end C4aCapSet.Flag
