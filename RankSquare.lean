module
public import FlagJump
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

lemma generate {X Z U : Sub b} (hx : X ≤ U) (hz : Z ≤ U)
    (hu : rk U ≤ rk X + 1) (hne : ¬ Z ≤ X) : X ⊔ Z = U := by
  apply rk_eq_sub (sup_le hx hz)
  by_contra h
  have e := rk_eq_sub (show X ≤ X ⊔ Z from le_sup_left) (by omega)
  exact hne ((show Z ≤ X ⊔ Z from le_sup_right).trans e.ge)

lemma hyper_cut {X U : Sub b} (hx : X ≤ U) (hr : rk U = rk X + 1) :
    ∃ a : Vec b, X = cut a U := by
  have ex : ∃ a ∈ perpSubspace X, a ∉ perpSubspace U := by
    by_contra! h
    have g : (perpSubspace X) ≤ (perpSubspace U) := h
    have m : Fintype.card (perpSubspace X) ≤ Fintype.card (perpSubspace U) :=
      Fintype.card_le_of_injective (fun v => ⟨v.val,g v.property⟩)
        (fun _ _ e => Subtype.ext (congrArg (fun z : perpSubspace U => z.val) e))
    rw [card_perpSubspace,card_perpSubspace] at m
    have hm : rk U ≤ b := by simpa [rk] using Finset.card_le_univ (pivotRows U)
    exact (not_lt.mpr m) (Nat.pow_lt_pow_right (by decide) (by unfold rk at *; omega))
  obtain ⟨a,ha,hu⟩ := ex
  have := cut_rank hu
  exact ⟨a,rk_eq_sub (le_inf hx (fun z hz => ha z hz)) (by omega)⟩

lemma meet_bound {X Z U : Sub b} (hx : X ≤ U) (hz : Z ≤ U) (hr : rk U = rk X+1) :
    rk Z ≤ rk (X ⊓ Z) + 1 := by
  obtain ⟨a,ha⟩ := hyper_cut hx hr
  have e : X ⊓ Z = cut a Z := by
    rw [ha]
    unfold cut
    rw [inf_right_comm,inf_eq_right.mpr hz]
  rw [e]
  have h := cut_num Z a
  cases t : fire Z a <;> rw [t] at h <;> simp at h <;> omega

lemma probe_two {A U V R W : Sub b} (hw : rk W ≤ rk A + 2)
    (hu : U ≤ W) (hv : V ≤ W) (hr : R ≤ W)
    (u : rk U = rk A + 1) (v : rk V = rk A + 1)
    (uv : U ⊓ V = A) (vr : V ⊓ R = A) (ru : R ⊓ U = A)
    {a : Vec b} (h0 : fire A a = false) (h1 : fire U a = true)
    (h2 : fire V a = true) (h3 : fire R a = true) : False := by
  have au : A ≤ U := uv ▸ (inf_le_left : U ⊓ V ≤ U)
  have av : A ≤ V := uv ▸ (inf_le_right : U ⊓ V ≤ V)
  have gen := generate hu hv (by omega) (by
    intro h
    rw [inf_eq_right.mpr h] at uv
    rw [uv] at h2
    simp [h0] at h2)
  have ca {X : Sub b} (hx : A ≤ X) (r : rk X = rk A + 1) (f : fire X a = true) :
      A = cut a X := by
    have := cut_rank ((fire_on ..).mp f)
    exact rk_eq_sub (le_inf hx (fun z hz => ((fire_off ..).mp h0) z hz)) (by omega)
  obtain ⟨r,rr,tr⟩ := act_wit ((fire_on ..).mp h3)
  have hm := hr rr
  rw [← gen] at hm
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp hm
  rw [← eq,dotProduct_add] at tr
  have one : ∀ i j : ZMod 2, i+j=1 → i=0 ∨ j=0 := by decide
  have ra : r ∈ A := by
    rcases one _ _ tr with he|he
    · have xa : x ∈ A := (ca au u h1).symm ▸ (cut_in hx he)
      rw [← vr]
      exact ⟨eq ▸ V.add_mem (av xa) hy,rr⟩
    · have ya : y ∈ A := (ca av v h2).symm ▸ (cut_in hy he)
      rw [← ru]
      exact ⟨rr,eq ▸ U.add_mem hx (au ya)⟩
  have z : dotProduct a r = 0 := ((fire_off ..).mp h0) _ ra
  rw [← eq,dotProduct_add,tr] at z
  exact one_ne_zero z

end
end C4aCapSet.Flag
