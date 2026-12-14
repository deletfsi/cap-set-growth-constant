module
public import LineMass
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

lemma shift_fire (X : Sub b) (a g : Vec b) :
    fire (cut a X) (a+g) = fire (cut a X) g := by
  have z : a+g ∈ perpSubspace (cut a X) ↔ g ∈ perpSubspace (cut a X) := by
    constructor
    · intro t x h
      have e : dotProduct (a+g) x = 0 := t x h
      rwa [add_dotProduct,show dotProduct a x = 0 from h.2,zero_add] at e
    · intro t x h
      rw [add_dotProduct,show dotProduct a x = 0 from h.2,zero_add,t x h]
  simp [fire,z]

def NeedBit (X : Sub b) (a g : Vec b) := fire X a = true ∧ fire (cut a X) g = false
lemma shift_bit {X : Sub b} {a g : Vec b} (h : NeedBit X a g) :
    fire X (a+g) = !fire X g := by
  have e : lit (digit (a,g) X) 2 = fire X (a+g) := light (a,g) X 2
  rw [← e]
  unfold digit
  simp only [h.1,h.2]
  cases fire X g <;> rfl

lemma shared_bit {X Y : Sub b} {a g : Vec b} (h : X ≤ Y) (hx : NeedBit X a g) (hy : NeedBit Y a g) :
    fire X g = fire Y g := by
  have f := @fire_mono b g X Y h
  have r := @fire_mono b (a+g) X Y h
  rw [shift_bit hx, shift_bit hy] at r
  cases e : fire X g <;> cases u : fire Y g <;> simp_all

lemma digit_pair (X : Sub b) (a g : Vec b) (q : Bool) (eq : NeedBit X a g → fire X g = q) :
    digit (a,g) X = digitOf (fire X a) (fire (cut a X) g) q ∧
    digit (a,a+g) X = digitOf (fire X a) (fire (cut a X) g) (!q) := by
  change digitOf (fire X a) (fire (cut a X) g) (fire X g) = _ ∧
    digitOf (fire X a) (fire (cut a X) (a+g)) (fire X (a+g)) = _
  rw [shift_fire]
  by_cases h : NeedBit X a g
  · rw [shift_bit h,eq h]; exact ⟨rfl,rfl⟩
  unfold NeedBit at h
  cases u : fire X a <;> cases v : fire (cut a X) g <;> simp only [u,v,digitOf] at h ⊢ <;> simp_all

def both (F : ℕ → ℕ → ℕ) (i j k l : Bool) : ℕ :=
  F (digitOf i k false) (digitOf j l false) + F (digitOf i k true) (digitOf j l true)
def doubleMass (r s : ℕ) (F : ℕ → ℕ → ℕ) : ℕ :=
  mix r s fun i j => mix (r-i.toNat) (s-j.toNat) (both F i j)

lemma sum_pair {X Y : Sub b} (h : X ≤ Y) (F : ℕ → ℕ → ℕ) (a g : Vec b) :
    F (digit (a,g) X) (digit (a,g) Y) + F (digit (a,a+g) X) (digit (a,a+g) Y) =
    both F (fire X a) (fire Y a) (fire (cut a X) g) (fire (cut a Y) g) := by
  have ex : ∃ q, (NeedBit X a g → fire X g = q) ∧ (NeedBit Y a g → fire Y g = q) := by
    by_cases u : NeedBit X a g
    · exact ⟨fire X g,fun _ => rfl,fun v => (shared_bit h u v).symm⟩
    exact ⟨fire Y g,fun e => False.elim (u e),fun _ => rfl⟩
  obtain ⟨q,u,v⟩ := ex
  obtain ⟨e1,e2⟩ := digit_pair X a g q u
  obtain ⟨e3,e4⟩ := digit_pair Y a g q v
  rw [e1,e2,e3,e4]
  cases q
  · rfl
  · exact add_comm _ _

lemma fixed_row {X Y : Sub b} (h : X ≤ Y) (hs : rk Y ≤ 4) (F : ℕ → ℕ → ℕ) (a : Vec b) :
    av (fun g => (F (digit (a,g) X) (digit (a,g) Y) : ℝ)) =
    (mix (rk X - (fire X a).toNat) (rk Y - (fire Y a).toNat) (both F (fire X a) (fire Y a)) : ℝ) * (1/32) := by
  let f := fun g => (F (digit (a,g) X) (digit (a,g) Y) : ℝ)
  have hn : av (fun g => f (a+g)) = av f := by
    unfold av
    exact congrArg (fun z : ℝ => z / Fintype.card (Vec b)) (Equiv.sum_comp (Equiv.addLeft a) f)
  have he := av_line (cut_mono a h) ((rk_le (show cut a Y ≤ Y from inf_le_left)).trans hs)
    (both F (fire X a) (fire Y a))
  have gg : av (fun g => f g + f (a+g)) =
      av (fun g => (both F (fire X a) (fire Y a) (fire (cut a X) g) (fire (cut a Y) g) : ℝ)) := by
    apply av_ext
    intro g
    unfold f
    rw [← Nat.cast_add,sum_pair h]
  rw [av_add,hn,he] at gg
  have h1 := cut_num X a
  have h2 := cut_num Y a
  rw [show rk X - (fire X a).toNat = rk (cut a X) by omega,
      show rk Y - (fire Y a).toNat = rk (cut a Y) by omega]
  change av f = _
  linarith

lemma av_face {X Y : Sub b} (h : X ≤ Y) (hs : rk Y ≤ 4) (F : ℕ → ℕ → ℕ) :
    av (fun A : Face b => (F (digit A X) (digit A Y) : ℝ)) =
    (doubleMass (rk X) (rk Y) F : ℝ) / 512 := by
  rw [av_prod]
  simp_rw [fixed_row h hs F]
  let G := fun (i j : Bool) => mix (rk X-i.toNat) (rk Y-j.toNat) (both F i j)
  change av (fun a => (G (fire X a) (fire Y a) : ℝ) * (1/32)) = _
  rw [av_mul,av_line h hs G]
  unfold doubleMass
  change (mix (rk X) (rk Y) G : ℝ) / 16 * (1/32) = (mix (rk X) (rk Y) G : ℝ) / 512
  ring

end
end C4aCapSet.Flag
