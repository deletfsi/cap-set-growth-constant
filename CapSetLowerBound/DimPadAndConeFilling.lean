module

public import CapSetLowerBound.BaseNodeAndRays

@[expose] public section

namespace C4aCapSet

section
/-! ## All-Dimension Padding, 3-Level Fiber Hierarchy, and Cone Filling -/

/-- **All-dimension padding**: upgrades a weighted cap-set family along multiples of `step ≥ 1`
into a uniform lower bound for EVERY dimension `k : ℕ` (padding the remainder `< step` by the
all-`1` singleton word). -/
lemma capSet_all_dims_of_step {step : ℕ} (hstep : 1 ≤ step) {x c r : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hmult : ∀ m : ℕ, ∃ W : Finset (Fin (step * m) → ZMod 3),
      IsGenCapSet W ∧ c * r ^ (step * m) ≤ wtSet (fun _ => x) W) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ k : ℕ, ∃ W : Finset (Fin k → ZMod 3),
      IsGenCapSet W ∧ c' * r ^ k ≤ wtSet (fun _ => x) W := by
  classical
  let rCap := max (1 : ℝ) (2 * r)
  refine ⟨c * (1 / rCap) ^ step, by positivity, fun k => ?_⟩
  set q := k / step; set rem := k % step
  have hk : step * q + rem = k := Nat.div_add_mod k step
  have hrem : rem < step := Nat.mod_lt k (by omega)
  rcases hmult q with ⟨Wq, hWq_cap, hWq_wt⟩
  have ⟨Wrem_cap, Wrem_wt⟩ := isGenCapSet_singleton_ones (Fin rem) (fun _ => x)
  rcases isGenCapSet_sum_prod hWq_cap Wrem_cap with ⟨Wsum, hWsum_cap, hWsum_wt⟩
  let e : Fin k ≃ Fin (step * q) ⊕ Fin rem := (finCongr hk.symm).trans finSumFinEquiv.symm
  have hx_eq : Sum.elim (fun _ : Fin (step * q) => x) (fun _ : Fin rem => x) ∘ e = fun _ : Fin k => x := by
    funext i; dsimp only [Function.comp_apply]; cases e i <;> rfl
  have ⟨hWcap, hWwt⟩ := isGenCapSet_reindex
    (x := Sum.elim (fun _ : Fin (step * q) => x) (fun _ : Fin rem => x)) e hWsum_cap
  refine ⟨_, hWcap, ?_⟩
  rw [← hx_eq, hWwt, hWsum_wt, Wrem_wt, Fintype.card_fin]
  calc c * (1 / rCap) ^ step * r ^ k
      = (c * r ^ (step * q)) * ((1 / rCap) ^ step * r ^ rem) := by rw [← hk, pow_add]; ring
    _ ≤ wtSet (fun _ => x) Wq * (1 / 2 : ℝ) ^ rem :=
        mul_le_mul hWq_wt (inv_cap_pow_mul_le_half hr hrem.le) (by positivity) (le_trans (by positivity) hWq_wt)

/-- Shared helper: uniform Type-1 chain + dimension padding + single-alphabet fiber pullback
from a `(a + 1)`-ary node (`144 ≤ a + 1`) into `(InF, phi)` with active rate `V * r`. -/
private theorem capSet_of_uniform_type1_chain {a : ℕ} (ha : 143 ≤ a)
    {InF : Vec7 → Prop} {phi : Vec7 → ZMod 3}
    (hZeroSum : ∀ {u v w}, InF u → InF v → InF w → u + v + w = 0 → phi u + phi v + phi w = 0)
    {c0 c1 c2 V z Lz r : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hV : 0 < V)
    (hz : 0 < z) (hLz : 0 < Lz) (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ)) (hr : 0 < r)
    (hFib0 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 0) ∧ IsVec7Cap C ∧ c0 * (1 : ℝ) ^ k ≤ (C.card : ℝ))
    (hFib1 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 1) ∧ IsVec7Cap C ∧ c1 * (V / 2) ^ k ≤ (C.card : ℝ))
    (hFib2 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i) ∧ phi (p i) = 2) ∧ IsVec7Cap C ∧ c2 * (V / 2) ^ k ≤ (C.card : ℝ))
    (hquad : (r ^ a) ^ 2 <
      (z / 3 * etaOpt1 * ((a : ℝ) / V)) * (r ^ a) + (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ c_out : ℝ, 0 < c_out ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i)) ∧ IsVec7Cap C ∧ (c0 * c1 * c2 * c_out) * (V * r) ^ k ≤ (C.card : ℝ) := by
  classical
  have hsum_a : ∑ _r : Fin ((a + 1) - 1), (1 / V) = (a : ℝ) / V := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, show a + 1 - 1 = a by omega, nsmul_eq_mul]; ring
  rcases type1_chain_exists (b := a + 1) (by omega) (fun _ : Fin ((a + 1) - 1) => 1 / V)
    (fun _ => by positivity) (by rw [hsum_a]; positivity) hz hLz hcap (pow_pos hr a)
    (by rwa [hsum_a]) with ⟨d, hd, hchain⟩
  have hmult : ∀ m : ℕ, ∃ W : Finset (Fin ((a * d) * m) → ZMod 3),
      IsGenCapSet W ∧ (1 / Lz ^ d) * r ^ ((a * d) * m) ≤ wtSet (fun _ => 1 / V) W := fun m => by
    rcases hchain m with ⟨W0, hW0_cap, hW0_wt⟩
    let e : Fin ((a * d) * m) ≃ Fin d × Fin m × Fin ((a + 1) - 1) :=
      (equivFinMul3 a d m).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (finCongr (by omega))))
    have ⟨hWc, hWw⟩ := isGenCapSet_reindex (x := fun _ : Fin d × Fin m × Fin ((a + 1) - 1) => 1 / V) e hW0_cap
    refine ⟨_, hWc, ?_⟩
    rw [show ((fun _ : Fin d × Fin m × Fin ((a + 1) - 1) => 1 / V) ∘ e) = fun _ => 1 / V from rfl] at hWw
    rw [hWw]
    calc (1 / Lz ^ d) * r ^ ((a * d) * m)
        = (1 / Lz ^ d) * ((r ^ a) ^ d) ^ m := by rw [← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ _ := hW0_wt
  rcases capSet_all_dims_of_step (step := a * d) (Nat.mul_pos (by omega) hd) (by positivity) hr hmult with
    ⟨c_w, hc_w, hall⟩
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
theorem star_fiber_cap_exists {InS : Vec7 → Prop} (S : StarFiberSpec InS)
    {z Lz s : ℝ} (hz : 0 < z) (hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hs : 0 < s)
    (hquad : (s ^ 251) ^ 2 <
      (z / 3 * etaOpt1 * (251 / 22 : ℝ)) * (s ^ 251) + (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ c_s : ℝ, 0 < c_s ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i)) ∧ IsVec7Cap C ∧ c_s * (6 + 22 * s) ^ k ≤ (C.card : ℝ) := by
  classical
  rcases capSet_of_uniform_type1_chain (a := 251) (by omega)
    (fun hu hv hw h => S.chi_zero_sum hu hv hw h)
    (c0 := 1) zero_le_one zero_le_one zero_le_one (by norm_num : (0 : ℝ) < 22) hz hLz hcap hs
    (by simpa only [Nat.cast_one] using single_capSet_pow (S.fiber_cap 0) S.card_0)
    (by simpa [show (22 : ℝ) / 2 = 11 by norm_num] using single_capSet_pow (S.fiber_cap 1) S.card_1)
    (by simpa [show (22 : ℝ) / 2 = 11 by norm_num] using single_capSet_pow (S.fiber_cap 2) S.card_2)
    (by norm_num at hquad ⊢; exact hquad) with ⟨c_s, hc_s, hAct⟩
  refine ⟨c_s, hc_s, ?_⟩
  simpa using capSet_union_iso_active S.iso_sub S.act_sub S.disj S.isolated S.card_iso
    (by simpa [one_mul] using hAct)

/-- **Level 2 (`MarkedNonzeroFiberSpec`)**: cap sets in any 83-point nonzero fiber of `M`
(`24` iso + `1` zero + two 29-pt star fibers) of size `≥ c_v * (24 + (12 + 44 * s) * v) ^ k`. -/
theorem marked_nonzero_fiber_cap_exists {InF : Vec7 → Prop} (F : MarkedNonzeroFiberSpec InF)
    {z Lz s v : ℝ} (hz : 0 < z) (hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hs : 0 < s) (hv : 0 < v)
    (hquad_s : (s ^ 251) ^ 2 <
      (z / 3 * etaOpt1 * (251 / 22 : ℝ)) * (s ^ 251) + (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (hquad_v : (v ^ 640) ^ 2 <
      (z / 3 * etaOpt1 * (640 / (12 + 44 * s))) * (v ^ 640) + (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ c_v : ℝ, 0 < c_v ∧ ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InF (p i)) ∧ IsVec7Cap C ∧
      c_v * (24 + (12 + 44 * s) * v) ^ k ≤ (C.card : ℝ) := by
  classical
  set D := 12 + 44 * s
  have hD : 0 < D := by dsimp [D]; linarith
  have hD2 : D / 2 = 6 + 22 * s := by dsimp [D]; ring
  rcases star_fiber_cap_exists F.starP hz hLz hcap hs hquad_s with ⟨cP, hcP, hStarP⟩
  rcases star_fiber_cap_exists F.starM hz hLz hcap hs hquad_s with ⟨cM, hcM, hStarM⟩
  rcases capSet_of_uniform_type1_chain (a := 640) (by omega)
    (fun hu hv' hw h => F.psi_zero_sum hu hv' hw h)
    (c0 := 1) zero_le_one hcP.le hcM.le hD hz hLz hcap hv
    (by simpa only [Nat.cast_one] using single_capSet_pow F.zero_cap F.card_zero)
    (by simpa [hD2] using hStarP) (by simpa [hD2] using hStarM)
    (by norm_num at hquad_v ⊢; exact hquad_v) with ⟨c_w, hc_w, hRest⟩
  refine ⟨cP * cM * c_w, by positivity, ?_⟩
  simpa [one_mul] using capSet_union_iso_active F.iso_sub F.rest_sub F.disj F.isolated F.card_iso hRest

/-- **Level 3a (`M_0` zero fiber)**: cap sets in `InM0` (`4` iso + `12` active via `projM0C`)
of size `≥ (1 / Lz) * (4 + 4 * z) ^ k` for every `k : ℕ`. -/
theorem m0_fiber_cap_exists
    {z Lz : ℝ} (_hz : 0 < z) (_hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ)) :
    ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InM0 (p i)) ∧ IsVec7Cap C ∧
      (1 / Lz) * (4 + 4 * z) ^ k ≤ (C.card : ℝ) := by
  classical
  have hM0C : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InM0C (p i)) ∧ IsVec7Cap C ∧ (1 / Lz) * (4 * z) ^ k ≤ (C.card : ℝ) := fun k => by
    rcases exists_maxGenCapSet (Fin k) with ⟨Wk, hWk_cap, hWk_card⟩; rw [Fintype.card_fin] at hWk_card
    rcases fiber_pullback_one (InS := InM0C) (φ := projM0C) (fun _ _ _ h => projM0C_zero_sum h)
      (c0 := 1) (c1 := 1) (c2 := 1) (Z := 4) (V := 8) zero_le_one zero_le_one (by norm_num)
      (by simpa using single_capSet_pow (m0C_fiber_cap 0) (m0C_fiber_card 0))
      (by simpa [show (8 : ℝ) / 2 = 4 by norm_num] using single_capSet_pow (m0C_fiber_cap 1) (m0C_fiber_card 1))
      (by simpa [show (8 : ℝ) / 2 = 4 by norm_num] using single_capSet_pow (m0C_fiber_cap 2) (m0C_fiber_card 2))
      hWk_cap with ⟨C, hCm, hCc, hCsz⟩
    have hwt : wtSet (fun _ : Fin k => (4 : ℝ) / 8) Wk = (Wk.card : ℝ) * (1 / 2 : ℝ) ^ k := by
      unfold wtSet
      have hterm : ∀ w ∈ Wk, wtWord (fun _ : Fin k => (4 : ℝ) / 8) w = (1 / 2 : ℝ) ^ k := fun w _ => by
        unfold wtWord
        calc ∏ i : Fin k, wtSym ((4 : ℝ) / 8) (w i) = ∏ _i : Fin k, (1 / 2 : ℝ) :=
              Finset.prod_congr rfl fun i _ => by unfold wtSym; split_ifs <;> norm_num
          _ = (1 / 2 : ℝ) ^ k := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    refine ⟨C, hCm, hCc, ?_⟩
    rw [hwt, hWk_card] at hCsz
    calc (1 / Lz) * (4 * z) ^ k
        = (1 * 1 * 1) * (8 : ℝ) ^ k * ((z ^ k / Lz) * (1 / 2 : ℝ) ^ k) := by
            have h48 : (4 : ℝ) ^ k = (8 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            rw [mul_pow, h48]; ring
      _ ≤ (1 * 1 * 1) * (8 : ℝ) ^ k * ((maxCapSet k : ℝ) * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcap k) (by positivity)) (by positivity)
      _ ≤ (C.card : ℝ) := hCsz
  simpa using capSet_union_iso_active inM0E_imp_inM0 inM0C_imp_inM0 m0E_disj_C
    m0E_isolated card_m0E hM0C

/-- Combine two two-weight cap sets on `(Fin A1 ⊕ Fin B1)` and `(Fin A2 ⊕ Fin B2)` into a single
two-weight cap set on `(Fin (A1 + A2) ⊕ Fin (B1 + B2))` with exact product of weights. -/
lemma isGenCapSet_add_two {A1 B1 A2 B2 : ℕ} {x y : ℝ}
    {W1 : Finset (Fin A1 ⊕ Fin B1 → ZMod 3)} {W2 : Finset (Fin A2 ⊕ Fin B2 → ZMod 3)}
    (h1 : IsGenCapSet W1) (h2 : IsGenCapSet W2) :
    ∃ W : Finset (Fin (A1 + A2) ⊕ Fin (B1 + B2) → ZMod 3),
      IsGenCapSet W ∧
      wtSet (Sum.elim (fun _ => x) (fun _ => y)) W =
        wtSet (Sum.elim (fun _ => x) (fun _ => y)) W1 *
        wtSet (Sum.elim (fun _ => x) (fun _ => y)) W2 := by
  classical
  rcases isGenCapSet_sum_prod (x1 := Sum.elim (fun _ : Fin A1 => x) (fun _ : Fin B1 => y))
    (x2 := Sum.elim (fun _ : Fin A2 => x) (fun _ : Fin B2 => y)) h1 h2 with ⟨W12, h12, hwt12⟩
  let e : Fin (A1 + A2) ⊕ Fin (B1 + B2) ≃ (Fin A1 ⊕ Fin B1) ⊕ (Fin A2 ⊕ Fin B2) :=
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      { toFun := fun s => match s with
          | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i) | Sum.inl (Sum.inr i) => Sum.inr (Sum.inl i)
          | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr j) | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
        invFun := fun s => match s with
          | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i) | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr i)
          | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl j) | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
        left_inv := fun s => by rcases s with (i | i) | (j | j) <;> rfl
        right_inv := fun s => by rcases s with (i | j) | (i | j) <;> rfl }
  let x12 := Sum.elim (Sum.elim (fun _ : Fin A1 => x) (fun _ : Fin B1 => y))
                      (Sum.elim (fun _ : Fin A2 => x) (fun _ : Fin B2 => y))
  have hx : x12 ∘ e = Sum.elim (fun _ : Fin (A1 + A2) => x) (fun _ : Fin (B1 + B2) => y) := funext fun s => by
    cases s with
    | inl i => dsimp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
               cases h : finSumFinEquiv.symm i <;> simp [h, x12]
    | inr j => dsimp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
               cases h : finSumFinEquiv.symm j <;> simp [h, x12]
  have ⟨hWcap, hWwt⟩ := isGenCapSet_reindex (x := x12) e h12
  refine ⟨_, hWcap, ?_⟩; rw [← hx, hWwt, hwt12]

/-- **Two-ray cone cap-set assembly**: combines Ray 1 `(137, 6)`, Ray 2 `(9, 718)`, and bounded
all-`1` remainder into a weighted cap set on `Fin A ⊕ Fin B` for EVERY `(A, B)` in the cone
`9 * B ≤ 718 * A ∧ 6 * A ≤ 137 * B`. -/
theorem cone_capSet_exists
    {x y z Lz p q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (h_1 : (p ^ 137 * q ^ 6) ^ 2 <
      (z / 3 * etaOpt1 * (137 * x + 6 * y)) * (p ^ 137 * q ^ 6) +
      (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (h_2 : let β := z / 3
      let U0 := β * etaOpt1 * (3 * x + 180 * y)
      let R0 := β * bOpt1 / U0
      ((p ^ 9 * q ^ 718) / U0 ^ 3) ^ 2 <
        (β * etaOpt1 * (3 * R0 + 178 * y)) * ((p ^ 9 * q ^ 718) / U0 ^ 3) +
        β ^ 2 * etaOpt1 * bOpt1) :
    ∃ c_cone : ℝ, 0 < c_cone ∧
      ∀ A B : ℕ, 9 * B ≤ 718 * A → 6 * A ≤ 137 * B →
        ∃ W : Finset (Fin A ⊕ Fin B → ZMod 3),
          IsGenCapSet W ∧ c_cone * p ^ A * q ^ B ≤ wtSet (Sum.elim (fun _ => x) (fun _ => y)) W := by
  classical
  rcases ray1_137_6_exists hx hy hz hLz hcap hp hq h_1 with ⟨d1, hd1, c1, hc1, hray1⟩
  rcases ray2_9_718_exists hx hy hz hLz hcap hp hq h_2 with ⟨d2, hd2, c2, hc2, hray2⟩
  let RA := 137 * d1 + 9 * d2; let RB := 6 * d1 + 718 * d2
  let pCap := max (1 : ℝ) (2 * p); let qCap := max (1 : ℝ) (2 * q)
  let c_cone := c1 * c2 * (1 / pCap) ^ RA * (1 / qCap) ^ RB
  refine ⟨c_cone, by positivity, fun A B hAB1 hAB2 => ?_⟩
  set num1 := 718 * A - 9 * B; set num2 := 137 * B - 6 * A
  set n1 := num1 / (98312 * d1); set n2 := num2 / (98312 * d2)
  have hd1_pos : 0 < 98312 * d1 := by omega
  have hd2_pos : 0 < 98312 * d2 := by omega
  have hn1_le : 98312 * d1 * n1 ≤ num1 := Nat.mul_div_le num1 (98312 * d1)
  have hn1_lt : num1 < 98312 * d1 * n1 + 98312 * d1 := by
    rw [mul_comm (98312 * d1) n1]; exact Nat.lt_div_mul_add (a := num1) hd1_pos
  have hn2_le : 98312 * d2 * n2 ≤ num2 := Nat.mul_div_le num2 (98312 * d2)
  have hn2_lt : num2 < 98312 * d2 * n2 + 98312 * d2 := by
    rw [mul_comm (98312 * d2) n2]; exact Nat.lt_div_mul_add (a := num2) hd2_pos
  have hA_id : 137 * num1 + 9 * num2 = 98312 * A := by omega
  have hB_id : 6 * num1 + 718 * num2 = 98312 * B := by omega
  set A1 := 137 * d1 * n1; set B1 := 6 * d1 * n1; set A2 := 9 * d2 * n2; set B2 := 718 * d2 * n2
  have hA_le : A1 + A2 ≤ A := Nat.le_of_mul_le_mul_left (calc
    98312 * (A1 + A2) = 137 * (98312 * d1 * n1) + 9 * (98312 * d2 * n2) := by ring
    _ ≤ 137 * num1 + 9 * num2 := Nat.add_le_add (Nat.mul_le_mul_left 137 hn1_le) (Nat.mul_le_mul_left 9 hn2_le)
    _ = 98312 * A := hA_id) (by decide)
  have hB_le : B1 + B2 ≤ B := Nat.le_of_mul_le_mul_left (calc
    98312 * (B1 + B2) = 6 * (98312 * d1 * n1) + 718 * (98312 * d2 * n2) := by ring
    _ ≤ 6 * num1 + 718 * num2 := Nat.add_le_add (Nat.mul_le_mul_left 6 hn1_le) (Nat.mul_le_mul_left 718 hn2_le)
    _ = 98312 * B := hB_id) (by decide)
  set rA := A - (A1 + A2); set rB := B - (B1 + B2)
  have hA_eq : A1 + A2 + rA = A := Nat.add_sub_of_le hA_le
  have hB_eq : B1 + B2 + rB = B := Nat.add_sub_of_le hB_le
  have hrA_le : rA ≤ RA := (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (calc
    98312 * (A1 + A2) + 98312 * rA
        = 98312 * A := by rw [← Nat.mul_add, hA_eq]
    _ = 137 * num1 + 9 * num2 := hA_id.symm
    _ < 137 * (98312 * d1 * n1 + 98312 * d1) + 9 * (98312 * d2 * n2 + 98312 * d2) :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hn1_lt (by decide))
          (Nat.mul_lt_mul_of_pos_left hn2_lt (by decide))
    _ = 98312 * (A1 + A2) + 98312 * RA := by dsimp [A1, A2, RA]; ring))).le
  have hrB_le : rB ≤ RB := (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (calc
    98312 * (B1 + B2) + 98312 * rB
        = 98312 * B := by rw [← Nat.mul_add, hB_eq]
    _ = 6 * num1 + 718 * num2 := hB_id.symm
    _ < 6 * (98312 * d1 * n1 + 98312 * d1) + 718 * (98312 * d2 * n2 + 98312 * d2) :=
        Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hn1_lt (by decide))
          (Nat.mul_lt_mul_of_pos_left hn2_lt (by decide))
    _ = 98312 * (B1 + B2) + 98312 * RB := by dsimp [B1, B2, RB]; ring))).le
  rcases hray1 n1 with ⟨W1, hW1_cap, hW1_wt⟩; rcases hray2 n2 with ⟨W2, hW2_cap, hW2_wt⟩
  have ⟨Wrem_cap, Wrem_wt⟩ := isGenCapSet_singleton_ones (Fin rA ⊕ Fin rB) (Sum.elim (fun _ => x) (fun _ => y))
  rcases isGenCapSet_add_two (x := x) (y := y) hW1_cap hW2_cap with ⟨W12, hW12_cap, hW12_wt⟩
  rcases isGenCapSet_add_two (x := x) (y := y) hW12_cap Wrem_cap with ⟨W123, hW123_cap, hW123_wt⟩
  let eFin : Fin A ⊕ Fin B ≃ Fin (A1 + A2 + rA) ⊕ Fin (B1 + B2 + rB) :=
    Equiv.sumCongr (finCongr hA_eq.symm) (finCongr hB_eq.symm)
  have hx_fin : Sum.elim (fun _ : Fin (A1 + A2 + rA) => x) (fun _ : Fin (B1 + B2 + rB) => y) ∘ eFin =
      Sum.elim (fun _ : Fin A => x) (fun _ : Fin B => y) := funext fun s => by cases s <;> rfl
  have ⟨hW_cap, hW_wt_eq⟩ := isGenCapSet_reindex
    (x := Sum.elim (fun _ : Fin (A1 + A2 + rA) => x) (fun _ : Fin (B1 + B2 + rB) => y)) eFin hW123_cap
  refine ⟨_, hW_cap, ?_⟩
  rw [← hx_fin, hW_wt_eq, hW123_wt, hW12_wt, Wrem_wt, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
  have h12_bd := mul_le_mul hW1_wt hW2_wt (by positivity) (le_trans (by positivity) hW1_wt)
  have hrAB_bd := mul_le_mul (inv_cap_pow_mul_le_half hp hrA_le) (inv_cap_pow_mul_le_half hq hrB_le) (by positivity) (by positivity)
  calc c_cone * p ^ A * q ^ B
      = ((c1 * p ^ A1 * q ^ B1) * (c2 * p ^ A2 * q ^ B2)) *
        (((1 / pCap) ^ RA * p ^ rA) * ((1 / qCap) ^ RB * q ^ rB)) := by
          rw [← hA_eq, ← hB_eq, pow_add, pow_add, pow_add, pow_add]; dsimp [c_cone]; ring
    _ ≤ _ := mul_le_mul h12_bd hrAB_bd (by positivity) (le_trans (by positivity) h12_bd)

/-- **Master Cone Filling Theorem (Lu Proposition 5.2)**:
given `0 < z < capSetConstant` and strict positive rational/real price witnesses `(s, v, p, q)`
satisfying the four quadratic inequalities of `b = 252, 641, 144, (183 → 182)`, there exists a
strictly positive constant `c_fill > 0` such that for EVERY `(A, B)` in the cone
`9 * B ≤ 718 * A ∧ 6 * A ≤ 137 * B`, there is an open cap set `C` on `alphabet7DSpec` of size
`C.card ≥ c_fill * (N * p) ^ A * (128 * q) ^ B` (where `D = 12 + 44*s`, `N = 48 + 2*D*v`). -/
theorem filling_on_cone
    {z s v p q : ℝ}
    (hz : 0 < z) (hzlt : z < capSetConstant)
    (hs : 0 < s) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (h_s : (s ^ 251) ^ 2 <
      (z / 3 * etaOpt1 * (251 / 22 : ℝ)) * (s ^ 251) + (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (h_v : (v ^ 640) ^ 2 <
      (z / 3 * etaOpt1 * (640 / (12 + 44 * s))) * (v ^ 640) + (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (h_1 : (p ^ 137 * q ^ 6) ^ 2 <
      (z / 3 * etaOpt1 * (137 * ((4 + 4 * z) / (48 + 2 * (12 + 44 * s) * v)) + 6 * (1 / 16 : ℝ))) *
        (p ^ 137 * q ^ 6) + (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (h_2 : let U0 := z / 3 * etaOpt1 * (3 * ((4 + 4 * z) / (48 + 2 * (12 + 44 * s) * v)) + 180 * (1 / 16 : ℝ))
      let R0 := z / 3 * bOpt1 / U0
      ((p ^ 9 * q ^ 718) / U0 ^ 3) ^ 2 <
        (z / 3 * etaOpt1 * (3 * R0 + 178 * (1 / 16 : ℝ))) * ((p ^ 9 * q ^ 718) / U0 ^ 3) +
        (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ c_fill : ℝ, 0 < c_fill ∧
      ∀ A B : ℕ, 9 * B ≤ 718 * A → 6 * A ≤ 137 * B →
        ∃ C : Finset ((Fin A → Vec7) × (Fin B → Vec7)),
          IsValidOpenCap InM InUAct A B C ∧
          c_fill * ((48 + 2 * (12 + 44 * s) * v) * p) ^ A * (128 * q) ^ B ≤ (C.card : ℝ) := by
  classical
  set N := 48 + 2 * (12 + 44 * s) * v
  have hD : 0 < 12 + 44 * s := by linarith
  have hN : 0 < N := by dsimp [N]; nlinarith
  set x := (4 + 4 * z) / N; set y : ℝ := 1 / 16
  have hx : 0 < x := div_pos (by linarith) hN
  have hy : 0 < y := by dsimp [y]; norm_num
  rcases exists_Lz_lower hz hzlt with ⟨Lz, hLz, hcap⟩
  have hM0 := m0_fiber_cap_exists hz hLz hcap
  rcases marked_nonzero_fiber_cap_exists mPFiberSpec hz hLz hcap hs hv h_s h_v with ⟨cP, hcP, hMP⟩
  rcases marked_nonzero_fiber_cap_exists mMFiberSpec hz hLz hcap hs hv h_s h_v with ⟨cM, hcM, hMM⟩
  rcases cone_capSet_exists hx hy hz hLz hcap hp hq h_1 h_2 with ⟨c_cone, hc_cone, hcone⟩
  let c_fill := ((1 / Lz) * cP * cM) * (1 * 1 * 1) * c_cone
  refine ⟨c_fill, by positivity, fun A B hAB1 hAB2 => ?_⟩
  rcases hcone A B hAB1 hAB2 with ⟨W, hW_cap, hW_wt⟩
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

end

end C4aCapSet
