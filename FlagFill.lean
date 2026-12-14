module
public import FlagBlock
/- The fiber lemmas adapt DimPadAndConeFilling.lean, CC BY-NC-SA 4.0.
   Replace the two mixed rays by independent scalar rates. -/
@[expose] public section
namespace C4aCapSet.Flag
open Filter Topology
set_option maxHeartbeats 2000000
private theorem active_rate
    {InF : Vec7 → Prop} {phi : Vec7 → ZMod 3}
    (hZeroSum : ∀ {u v w}, InF u → InF v → InF w → u + v + w = 0 → phi u + phi v + phi w = 0)
    {c0 c1 c2 V r : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hV : 0 < V)
    (hFib0 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 0) ∧ IsVec7Cap C ∧ c0 * (1 : ℝ) ^ k ≤ (C.card : ℝ))
    (hFib1 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 1) ∧ IsVec7Cap C ∧ c1 * (V / 2) ^ k ≤ (C.card : ℝ))
    (hFib2 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 2) ∧ IsVec7Cap C ∧ c2 * (V / 2) ^ k ≤ (C.card : ℝ))
    (h : Rate (1 / V) r) :
    ∃ c_out : ℝ, 0 < c_out ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i)) ∧ IsVec7Cap C ∧ (c0 * c1 * c2 * c_out) * (V * r) ^ k ≤ (C.card : ℝ) := by
  classical
  obtain ⟨c_w,hc_w,hall⟩ := h
  refine ⟨c_w, hc_w, fun k => ?_⟩
  rcases hall k with ⟨W, hW_cap, hW_wt⟩
  rcases fiber_pullback_one (InS := InF) (φ := phi) (fun hu hv hw h => hZeroSum hu hv hw h)
    hc1 hc2 hV hFib0 hFib1 hFib2 hW_cap with ⟨C, hCm, hCc, hCsz⟩
  refine ⟨C, hCm, hCc, ?_⟩
  calc (c0 * c1 * c2 * c_w) * (V * r) ^ k
      = (c0 * c1 * c2) * V ^ k * (c_w * r ^ k) := by rw [mul_pow]; ring
    _ ≤ (c0 * c1 * c2) * V ^ k * wtSet (fun _ => 1 / V) W := mul_le_mul_of_nonneg_left hW_wt (by positivity)
    _ ≤ (C.card : ℝ) := hCsz
/-- **Level 1 (`StarFiberSpec`)**: cap sets in any 29-point star fiber (`6` iso + `1+11+11` active)
of size `≥ c_s * (6 + 22 * s) ^ k` for every `k : ℕ`. -/
theorem flag_star {InS : Vec7 → Prop} (S : StarFiberSpec InS)
    {s : ℝ} (h : Rate (1 / 22) s) :
    ∃ c_s : ℝ, 0 < c_s ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i)) ∧ IsVec7Cap C ∧ c_s * (6 + 22 * s) ^ k ≤ (C.card : ℝ) := by
  classical
  rcases active_rate
    (fun hu hv hw h => S.chi_zero_sum hu hv hw h)
    (c0 := 1) zero_le_one zero_le_one zero_le_one (by norm_num : (0 : ℝ) < 22)
    (by simpa only [Nat.cast_one] using single_capSet_pow (S.fiber_cap 0) S.card_0)
    (by simpa [show (22 : ℝ) / 2 = 11 by norm_num] using single_capSet_pow (S.fiber_cap 1) S.card_1)
    (by simpa [show (22 : ℝ) / 2 = 11 by norm_num] using single_capSet_pow (S.fiber_cap 2) S.card_2)
    h with ⟨c_s, hc_s, hAct⟩
  refine ⟨c_s, hc_s, ?_⟩
  simpa using capSet_union_iso_active S.iso_sub S.act_sub S.disj S.isolated S.card_iso
    (by simpa [one_mul] using hAct)

/-- **Level 2 (`MarkedNonzeroFiberSpec`)**: cap sets in any 83-point nonzero fiber of `M`
(`24` iso + `1` zero + two 29-pt star fibers) of size `≥ c_v * (24 + (12 + 44 * s) * v) ^ k`. -/
theorem flag_nonzero {InF : Vec7 → Prop} (F : MarkedNonzeroFiberSpec InF)
    {s v : ℝ} (hs : 0 < s) (h_s : Rate (1 / 22) s)
    (h_v : Rate (1 / (12 + 44 * s)) v) :
    ∃ c_v : ℝ, 0 < c_v ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i)) ∧ IsVec7Cap C ∧
      c_v * (24 + (12 + 44 * s) * v) ^ k ≤ (C.card : ℝ) := by
  classical
  set D := 12 + 44 * s
  have hD : 0 < D := by dsimp [D]; linarith
  have hD2 : D / 2 = 6 + 22 * s := by dsimp [D]; ring
  rcases flag_star F.starP h_s with ⟨cP, hcP, hStarP⟩
  rcases flag_star F.starM h_s with ⟨cM, hcM, hStarM⟩
  rcases active_rate
    (fun hu hv' hw h => F.psi_zero_sum hu hv' hw h)
    (c0 := 1) zero_le_one hcP.le hcM.le hD
    (by simpa only [Nat.cast_one] using single_capSet_pow F.zero_cap F.card_zero)
    (by simpa [hD2] using hStarP) (by simpa [hD2] using hStarM)
    h_v with ⟨c_w, hc_w, hRest⟩
  refine ⟨cP * cM * c_w, by positivity, ?_⟩
  simpa [one_mul] using capSet_union_iso_active F.iso_sub F.rest_sub F.disj F.isolated F.card_iso hRest


theorem flag_fill
    {z s v p q : ℝ}
    (hz : 0 < z) (hzlt : z < capSetConstant)
    (hs : 0 < s) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (h_s : Rate (1 / 22) s)
    (h_v : Rate (1 / (12 + 44 * s)) v)
    (h_p : Rate ((4 + 4 * z) / (48 + 2 * (12 + 44 * s) * v)) p)
    (h_q : Rate (1 / 16) q) :
    ∃ c_fill : ℝ, 0 < c_fill ∧
      ∀ A B : ℕ, 
        ∃ C : Finset ((Fin A → Vec7) × (Fin B → Vec7)),
          IsValidOpenCap InM InUAct A B C ∧
          c_fill * ((48 + 2 * (12 + 44 * s) * v) * p) ^ A * (128 * q) ^ B ≤ (C.card : ℝ) := by
  classical
  set N := 48 + 2 * (12 + 44 * s) * v
  have hD : 0 < 12 + 44 * s := by linarith
  have hN : 0 < N := by dsimp [N]; nlinarith
  set x := (4 + 4 * z) / N; set y : ℝ := 1 / 16
  rcases exists_Lz_lower hz hzlt with ⟨Lz, hLz, hcap⟩
  have hM0 := m0_fiber_cap_exists hz hLz hcap
  rcases flag_nonzero mPFiberSpec hs h_s h_v with ⟨cP, hcP, hMP⟩
  rcases flag_nonzero mMFiberSpec hs h_s h_v with ⟨cM, hcM, hMM⟩

  obtain ⟨cp,hcp,wp⟩ := h_p
  obtain ⟨cq,hcq,wq⟩ := h_q
  let c_cone := cp * cq
  let c_fill := ((1 / Lz) * cP * cM) * (1 * 1 * 1) * c_cone
  refine ⟨c_fill, by dsimp [c_fill,c_cone]; positivity, fun A B => ?_⟩
  obtain ⟨W1,hcap1,hw1⟩ := wp A
  obtain ⟨W2,hcap2,hw2⟩ := wq B
  obtain ⟨W,hW_cap,hweq⟩ := isGenCapSet_sum_prod (x1 := fun _ => x) (x2 := fun _ => y) hcap1 hcap2
  have hW_wt : c_cone * p ^ A * q ^ B ≤ wtSet (Sum.elim (fun _ => x) (fun _ => y)) W := by
    rw [hweq, show c_cone * p ^ A * q ^ B = cp * p ^ A * (cq * q ^ B) by dsimp [c_cone]; ring]
    exact mul_le_mul hw1 hw2 (by positivity) (le_trans (by positivity) hw1)
  rcases fiber_pullback_two (InA := InM) (InB := InUAct) (φA := phiM) (φB := phiU)
    (fun hu hv' hw h => phiM_zero_sum hu hv' hw h) (fun hu hv' hw h => phiU_zero_sum hu hv' hw h)
    (cA0 := 1 / Lz) (cA1 := cP) (cA2 := cM) (ZA := 4 + 4 * z) (VA := N)
    (cB0 := 1) (cB1 := 1) (cB2 := 1) (ZB := 8) (VB := 128)
    hcP.le hcM.le hN zero_le_one zero_le_one zero_le_one (by norm_num) (by norm_num)
    (fun k => let ⟨C, hCm, hCc, hCsz⟩ := hM0 k; ⟨C, fun w hw i => (inM_phiM_iff (w i)).1.2 (hCm w hw i), hCc, hCsz⟩)
    (fun k => let ⟨C, hCm, hCc, hCsz⟩ := hMP k; ⟨C, fun w hw i => (inM_phiM_iff (w i)).2.1.2 (hCm w hw i), hCc,
      by rwa [show 24 + (12 + 44 * s) * v = N / 2 by dsimp [N]; ring] at hCsz⟩)
    (fun k => let ⟨C, hCm, hCc, hCsz⟩ := hMM k; ⟨C, fun w hw i => (inM_phiM_iff (w i)).2.2.2 (hCm w hw i), hCc,
      by rwa [show 24 + (12 + 44 * s) * v = N / 2 by dsimp [N]; ring] at hCsz⟩)
    (by simpa using single_capSet_pow (uAct_fiber_cap 0) uAct_fiber_card_0)
    (by simpa [show (128 : ℝ) / 2 = 64 by norm_num] using single_capSet_pow (uAct_fiber_cap 1) uAct_fiber_card_1)
    (by simpa [show (128 : ℝ) / 2 = 64 by norm_num] using single_capSet_pow (uAct_fiber_cap 2) uAct_fiber_card_2)
    hW_cap with ⟨C, hCvalid, hCsz⟩
  refine ⟨C, hCvalid, ?_⟩
  have hxy : Sum.elim (fun _ : Fin A => (4 + 4 * z) / N) (fun _ : Fin B => (8 : ℝ) / 128) =
      Sum.elim (fun _ : Fin A => x) (fun _ : Fin B => y) := funext fun s => by cases s <;> [rfl; (dsimp [y]; norm_num)]
  rw [hxy] at hCsz
  calc c_fill * (N * p) ^ A * (128 * q) ^ B
      = ((1 / Lz) * cP * cM) * (1 * 1 * 1) * N ^ A * (128 : ℝ) ^ B * (c_cone * p ^ A * q ^ B) := by
          rw [mul_pow, mul_pow]; dsimp [c_fill]; ring
    _ ≤ ((1 / Lz) * cP * cM) * (1 * 1 * 1) * N ^ A * (128 : ℝ) ^ B *
          wtSet (Sum.elim (fun _ => x) (fun _ => y)) W := mul_le_mul_of_nonneg_left hW_wt (by positivity)
    _ ≤ (C.card : ℝ) := hCsz

#print axioms flag_fill
end C4aCapSet.Flag
