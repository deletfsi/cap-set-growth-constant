module
public import FlagOuter
@[expose] public section
namespace C4aCapSet.Flag
open Filter Topology
set_option maxHeartbeats 2000000
noncomputable def eta : ℝ := 10661655 / 33554432
theorem eta_pos : 0 < eta := by norm_num [eta]

def SameSumSafe {b : ℕ} (S : Finset (Fin b → ZMod 3)) : Prop :=
  ∀ a ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + c + d = 0 →
    coordSum a = coordSum c → coordSum c = coordSum d → a = c ∧ c = d

def HasBlock (b : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → ∃ S : Finset (Fin b → ZMod 3),
    SameSumSafe S ∧ eta * b * x ≤ wtSet (fun _ => x) S

theorem repeat_safe {b : ℕ} {S : Finset (Fin b → ZMod 3)} (hS : SameSumSafe S)
    {x : ℝ} (m : ℕ) :
    ∃ W : Finset (Fin (b*m) → ZMod 3), IsGenCapSet W ∧
      (maxCapSet m : ℝ) * (wtSet (fun _ => x) S) ^ m ≤
        wtSet (fun _ => x) W * (3 : ℝ) ^ m := by
  classical
  obtain ⟨C,hC,hCM⟩ := exists_maxGenCapSet (Fin m)
  rw [Fintype.card_fin] at hCM
  let U := Fintype.piFinset (fun _ : Fin m => S)
  let π : (Fin m → Fin b → ZMod 3) → (Fin m → ZMod 3) := fun u j => coordSum (u j)
  let part (t : Fin m → ZMod 3) := U.filter fun u => π u - t ∈ C
  let flat : (Fin m → Fin b → ZMod 3) → (Fin m × Fin b → ZMod 3) := fun u p => u p.1 p.2
  let F (t : Fin m → ZMod 3) := (part t).image flat
  have hinj : Function.Injective flat := fun _ _ h => funext fun i => funext fun j => congrFun h (i,j)
  have good : ∀ t, IsGenCapSet (F t) := by
    intro t a ha c hc d hd
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at hu hv hw
    intro hsum
    have hadd : ∀ i, u i + v i + w i = 0 :=
      fun i => funext fun j => by simpa [flat] using congrFun hsum (i,j)
    have hs : (π u - t) + (π v - t) + (π w - t) = 0 := by
      funext j
      have hj : coordSum (u j) + coordSum (v j) + coordSum (w j) = 0 := by
        unfold coordSum
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun k _ => by simpa using congrFun (hadd j) k
      simp only [π, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linear_combination hj - zmod3_add_self_three (t j)
    obtain ⟨e1,e2⟩ := hC _ hu.2 _ hv.2 _ hw.2 hs
    have ec : ∀ i, u i = v i ∧ v i = w i := fun i =>
      hS _ (Fintype.mem_piFinset.mp hu.1 i) _ (Fintype.mem_piFinset.mp hv.1 i)
         _ (Fintype.mem_piFinset.mp hw.1 i) (hadd i)
         (sub_left_inj.mp (congrFun e1 i)) (sub_left_inj.mp (congrFun e2 i))
    exact ⟨congrArg flat (funext fun i => (ec i).1), congrArg flat (funext fun i => (ec i).2)⟩
  let val (u : Fin m → Fin b → ZMod 3) := ∏ i, wtWord (fun _ => x) (u i)
  have hw : ∀ t, wtSet (fun _ => x) (F t) =
      ∑ u ∈ U, if π u - t ∈ C then val u else 0 := by
    intro t
    unfold F wtSet part
    rw [Finset.sum_image hinj.injOn, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold val wtWord
    rw [Fintype.prod_prod_type]
  have htot : ∑ t, wtSet (fun _ => x) (F t) = (maxCapSet m : ℝ) * wtSet (fun _ => x) S ^ m := by
    simp_rw [hw]
    rw [Finset.sum_comm]
    have ht : ∀ u, (∑ t, if π u - t ∈ C then val u else 0) = (maxCapSet m : ℝ) * val u := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_translate_hit, hCM]
    simp_rw [ht]
    rw [← Finset.mul_sum]
    have hp := sum_piFinset_prod (fun _ : Fin m => S) (fun _ u => wtWord (fun _ => x) u)
    simpa [U, val, wtSet] using congrArg (fun r : ℝ => (maxCapSet m : ℝ) * r) hp
  have hcard : Fintype.card (Fin m → ZMod 3) = 3 ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  obtain ⟨t,ht⟩ := exists_ge_of_avg_ge (Ω := Fin m → ZMod 3) (by rw [hcard]; positivity)
    (f := fun t => wtSet (fun _ => x) (F t))
    (c := (maxCapSet m : ℝ) * wtSet (fun _ => x) S ^ m / 3 ^ m)
    (by rw [htot,hcard]; push_cast; rw [div_mul_cancel₀ _ (by positivity)])
  let e : Fin (b*m) ≃ Fin m × Fin b := (finCongr (Nat.mul_comm b m)).trans finProdFinEquiv.symm
  obtain ⟨hW,he⟩ := isGenCapSet_reindex (x := fun _ => x) e (good t)
  exact ⟨_, hW, by change _ ≤ wtSet ((fun _ => x) ∘ e) _ * _; rw [he]; exact (div_le_iff₀ (by positivity)).mp ht⟩

def Rate (x r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ W : Finset (Fin k → ZMod 3),
      IsGenCapSet W ∧ c * r ^ k ≤ wtSet (fun _ => x) W

theorem rate_of_block {b : ℕ} (hb : 1 ≤ b) (hbS : HasBlock b) {z L x r : ℝ}
    (_hz : 0 < z) (hL : 0 < L) (hcap : ∀ g : ℕ, z ^ g / L ≤ (maxCapSet g : ℝ))
    (hx : 0 < x) (hr : 0 < r) (h : r ^ b * 3 ≤ z * (eta * b * x)) : Rate x r := by
  obtain ⟨S,hs,hw⟩ := hbS x hx
  apply capSet_all_dims_of_step hb (c := 1 / L) (by positivity) hr
  intro m
  obtain ⟨W,hW,ht⟩ := repeat_safe hs (x:=x) m
  refine ⟨W,hW,le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ)<3^m)⟩
  have he := eta_pos
  calc 1 / L * r ^ (b * m) * 3 ^ m
      = 1 / L * (r ^ b * 3) ^ m := by rw [mul_pow, pow_mul]; ring
    _ ≤ 1 / L * (z * (eta * b * x)) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h m) (by positivity)
    _ = (z ^ m / L) * (eta * b * x) ^ m := by rw [mul_pow]; ring
    _ ≤ (maxCapSet m : ℝ) * wtSet (fun _ => x) S ^ m :=
      mul_le_mul (hcap m) (pow_le_pow_left₀ (by positivity) hw m) (by positivity) (by positivity)
    _ ≤ _ := ht
#print axioms rate_of_block
end C4aCapSet.Flag
