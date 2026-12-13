module

public import CapSetLowerBound.SignedFlipAndType1

@[expose] public section

namespace C4aCapSet

section
/-! ## Type-1 Chain Theorem, Signed Base-Node Pullback, and Two Rays (`(137, 6)` & `(9, 718)`) -/

/-- Elementary strict-eigenvector bump without `Real.sqrt`:
if `h > 0`, `a ≥ 0`, `h^2 < a * h + c`, then there exists `h' > h` with `(h')^2 ≤ a * h' + c`. -/
lemma exists_strict_quad_root {h a c : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hquad : h ^ 2 < a * h + c) :
    ∃ h' : ℝ, h < h' ∧ h' ^ 2 ≤ a * h' + c := by
  set δ := a * h + c - h ^ 2
  have hδ : 0 < δ := by linarith
  set ε := min 1 (δ / (2 * h + 1))
  have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε * (2 * h + 1) ≤ δ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  refine ⟨h + ε, by linarith, ?_⟩
  nlinarith

/-- Helper: inductive `k`-layer eigenvector family for `type1_chain_exists`. -/
private lemma type1_chain_eig {b : ℕ} (hb : 144 ≤ b)
    (x_fresh : Fin (b - 1) → ℝ) (hxf : ∀ r, 0 ≤ x_fresh r)
    {z Lz h' : ℝ} (hz : 0 < z) (hLz : 0 < Lz) (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hh' : 0 < h')
    (hq' : h' ^ 2 ≤ (z / 3 * etaOpt1 * (∑ r : Fin (b - 1), x_fresh r)) * h' +
      (z / 3) ^ 2 * etaOpt1 * bOpt1)
    (n k : ℕ) (s_sc : ℝ) (hs_sc : 0 ≤ s_sc) :
    ∃ F : ColorableFamily (Fin k × Fin n × Fin (b - 1)) n,
      (1 / Lz ^ k) * (s_sc * h' ^ (k + 1)) ^ n ≤
        familyWt F (fun p => x_fresh p.2.2) (s_sc * (z / 3 * etaOpt1)) (s_sc * h') := by
  classical
  set β := z / 3
  set t := ∑ r : Fin (b - 1), x_fresh r
  have hmono_wt : ∀ {ι : Type} [Fintype ι] (F : ColorableFamily ι n)
      (x : ι → ℝ) (_ : ∀ i, 0 ≤ x i) {a0 a1 b0 b1 : ℝ},
      0 ≤ a0 → 0 ≤ a1 → a0 ≤ b0 → a1 ≤ b1 → familyWt F x a0 a1 ≤ familyWt F x b0 b1 := by
    intro ι _ F x hx a0 a1 b0 b1 ha0 ha1 h0le h1le
    unfold familyWt
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wtWord_nonneg hx w)
    exact prod_le_prod_real Finset.univ (fun j _ => outWt_nonneg ha0 ha1 _)
      (fun j _ => by unfold outWt; split_ifs <;> assumption)
  induction k generalizing s_sc with
  | zero =>
    let F0 : ColorableFamily (Fin 0 × Fin n × Fin (b - 1)) n :=
      { A := Finset.univ
        f _ := fun _ => 1
        recovery _ _ _ _ _ _ _ := ⟨funext fun _ => zmod3_add_self_three 1, fun _ _ =>
          ⟨funext fun p => Fin.elim0 p.1, funext fun p => Fin.elim0 p.1⟩⟩ }
    refine ⟨F0, ?_⟩
    unfold familyWt F0 wtWord
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    have huniv : (Finset.univ : Finset (Fin 0 × Fin n × Fin (b - 1) → ZMod 3)) = {fun p => Fin.elim0 p.1} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext p; exact Fin.elim0 p.1
    rw [huniv, Finset.sum_singleton]; simp [outWt, h10]
  | succ k ih =>
    rcases ih (s_sc * h') (mul_nonneg hs_sc hh'.le) with ⟨Fk, hFk⟩
    rcases type1_chain_step hb (fun p : Fin k × Fin n × Fin (b - 1) => x_fresh p.2.2)
      (fun p => hxf p.2.2) x_fresh hxf hz hLz (hcap n)
      (α0 := s_sc * (β * etaOpt1)) (α1 := s_sc * h')
      (mul_nonneg hs_sc (by unfold β etaOpt1; linarith)) (mul_nonneg hs_sc hh'.le) Fk with ⟨Fk1, hFk1⟩
    let eIdx : (Fin (k + 1) × Fin n × Fin (b - 1)) ≃
        (Fin k × Fin n × Fin (b - 1)) ⊕ (Fin n × Fin (b - 1)) :=
      { toFun := fun ⟨i, j, r⟩ => if hi : i.val < k then Sum.inl (⟨i.val, hi⟩, j, r) else Sum.inr (j, r)
        invFun := fun s => match s with
          | Sum.inl (i, j, r) => (⟨i.val, by omega⟩, j, r)
          | Sum.inr (j, r) => (⟨k, by omega⟩, j, r)
        left_inv := fun ⟨i, j, r⟩ => by
          dsimp only; split_ifs with hi <;> [rfl; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl]
        right_inv := fun s => by cases s with | inl p => rcases p with ⟨i, j, r⟩; simp [i.isLt] | inr p => simp }
    have hx_comp : ∀ p : Fin (k + 1) × Fin n × Fin (b - 1),
        Sum.elim (fun q : Fin k × Fin n × Fin (b - 1) => x_fresh q.2.2)
          (fun q : Fin n × Fin (b - 1) => x_fresh q.2) (eIdx p) = x_fresh p.2.2 := fun ⟨i, j, r⟩ => by
      by_cases hi : i.val < k <;> simp [eIdx, hi]
    let Fnew : ColorableFamily (Fin (k + 1) × Fin n × Fin (b - 1)) n :=
      { A := Fk1.A.image (fun v => v ∘ eIdx)
        f := fun w => Fk1.f (w ∘ eIdx.symm)
        recovery := fun w1 hw1 w2 hw2 w3 hw3 hsum => by
          rcases Finset.mem_image.1 hw1 with ⟨v1, hv1, rfl⟩
          rcases Finset.mem_image.1 hw2 with ⟨v2, hv2, rfl⟩
          rcases Finset.mem_image.1 hw3 with ⟨v3, hv3, rfl⟩
          have hcomp : ∀ v : ((Fin k × Fin n × Fin (b - 1)) ⊕ (Fin n × Fin (b - 1)) → ZMod 3),
              (v ∘ eIdx) ∘ eIdx.symm = v := fun v => funext fun s => by simp
          rw [hcomp v1, hcomp v2, hcomp v3]
          have hsum' : v1 + v2 + v3 = 0 := funext fun s => by
            simpa [Function.comp_apply, Pi.add_apply] using congrFun hsum (eIdx.symm s)
          have ⟨hf, hrec⟩ := Fk1.recovery v1 hv1 v2 hv2 v3 hv3 hsum'
          refine ⟨hf, fun h12 h23 => ?_⟩
          have ⟨hv12, hv23⟩ := hrec h12 h23; subst hv12; subst hv23; exact ⟨rfl, rfl⟩ }
    have hwt_new : familyWt Fnew (fun p => x_fresh p.2.2) (s_sc * (β * etaOpt1)) (s_sc * h') =
        familyWt Fk1 (Sum.elim (fun q => x_fresh q.2.2) (fun q => x_fresh q.2))
          (s_sc * (β * etaOpt1)) (s_sc * h') := by
      dsimp only [familyWt, Fnew]
      have hinj : Function.Injective (fun v : ((Fin k × Fin n × Fin (b - 1)) ⊕ (Fin n × Fin (b - 1)) → ZMod 3) => v ∘ eIdx) := by
        intro v1 v2 h; funext s; simpa using congrFun h (eIdx.symm s)
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcomp : (v ∘ eIdx) ∘ eIdx.symm = v := funext fun s => by simp
      rw [hcomp]; congr 1; unfold wtWord
      exact Fintype.prod_equiv eIdx _ _ (fun p => by simp [hx_comp p])
    refine ⟨Fnew, ?_⟩
    rw [hwt_new]
    have ha0_eq : β * etaOpt1 * (s_sc * h') = (s_sc * h') * (β * etaOpt1) := by ring
    have ha1_le : (s_sc * h') * h' ≤ β * etaOpt1 * t * (s_sc * h') + β * bOpt1 * (s_sc * (β * etaOpt1)) := by
      have hq_mul : s_sc * h' ^ 2 ≤ s_sc * (β * etaOpt1 * t * h' + β ^ 2 * etaOpt1 * bOpt1) :=
        mul_le_mul_of_nonneg_left hq' hs_sc
      linarith
    have hβ : 0 < β := by dsimp [β]; linarith
    have hη : 0 < etaOpt1 := by unfold etaOpt1; positivity
    have hmono := hmono_wt Fk (fun p : Fin k × Fin n × Fin (b - 1) => x_fresh p.2.2) (fun p => hxf p.2.2)
      (mul_nonneg (mul_nonneg hs_sc hh'.le) (by positivity))
      (mul_nonneg (mul_nonneg hs_sc hh'.le) hh'.le) (le_of_eq ha0_eq.symm) ha1_le
    calc (1 / Lz ^ (k + 1)) * (s_sc * h' ^ (k + 1 + 1)) ^ n
        = (1 / Lz) * ((1 / Lz ^ k) * ((s_sc * h') * h' ^ (k + 1)) ^ n) := by rw [pow_succ Lz k, pow_succ h' (k + 1)]; ring
      _ ≤ (1 / Lz) * familyWt Fk (fun p => x_fresh p.2.2) ((s_sc * h') * (β * etaOpt1)) ((s_sc * h') * h') :=
          mul_le_mul_of_nonneg_left hFk (by positivity)
      _ ≤ (1 / Lz) * familyWt Fk (fun p => x_fresh p.2.2) (β * etaOpt1 * (s_sc * h'))
            (β * etaOpt1 * t * (s_sc * h') + β * bOpt1 * (s_sc * (β * etaOpt1))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ _ := hFk1

/-- **Type-1 `d`-step chain theorem (ZERO `Real.sqrt`!)**:
if `b ≥ 144`, `x_fresh : Fin (b - 1) → ℝ` has positive sum `t`, and `h > 0` satisfies
`h^2 < (β * η * t) * h + β^2 * η * B`, then there exists a FIXED chain length `d ≥ 1` such that
for EVERY `n : ℕ`, there is a cap set `W ⊆ (Fin d × Fin n × Fin (b - 1) → ZMod 3)` of weight
`wtSet (fun p => x_fresh p.2.2) W ≥ (1 / Lz^d) * (h^d)^n`! -/
theorem type1_chain_exists {b : ℕ} (hb : 144 ≤ b)
    (x_fresh : Fin (b - 1) → ℝ) (hxf : ∀ r, 0 ≤ x_fresh r)
    (ht_pos : 0 < ∑ r : Fin (b - 1), x_fresh r)
    {z Lz : ℝ} (hz : 0 < z) (hLz : 0 < Lz) (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    {h : ℝ} (hh : 0 < h)
    (hquad : h ^ 2 < (z / 3 * etaOpt1 * (∑ r : Fin (b - 1), x_fresh r)) * h +
      (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ,
      ∃ W : Finset (Fin d × Fin n × Fin (b - 1) → ZMod 3),
        IsGenCapSet W ∧
        (1 / Lz ^ d) * (h ^ d) ^ n ≤ wtSet (fun p => x_fresh p.2.2) W := by
  classical
  set β := z / 3
  set t := ∑ r : Fin (b - 1), x_fresh r
  have hβ : 0 < β := by dsimp [β]; linarith
  have hη : 0 < etaOpt1 := by unfold etaOpt1; positivity
  have hB : 0 < bOpt1 := by unfold bOpt1; positivity
  have ha_nn : 0 ≤ β * etaOpt1 * t := by positivity
  rcases exists_strict_quad_root hh ha_nn hquad with ⟨h', hlt, hq'⟩
  have hh' : 0 < h' := lt_trans hh hlt
  set c_top := min 1 (β * etaOpt1 * t / h')
  have hc_top : 0 < c_top := lt_min zero_lt_one (div_pos (by positivity) hh')
  have htend : Filter.Tendsto (fun d : ℕ => (h' / h) ^ d) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hh).2 hlt)
  rcases ((htend.eventually_ge_atTop c_top⁻¹).and (Filter.eventually_ge_atTop 1)).exists with ⟨d, hd_ge, hd1⟩
  have hcd : h ^ d ≤ c_top * h' ^ d := by
    rw [div_pow] at hd_ge
    have h1 := (le_div_iff₀ (pow_pos hh d)).1 hd_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hc_top.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_top.ne', one_mul] at h2
  refine ⟨d, hd1, fun n => ?_⟩
  rcases type1_chain_eig hb x_fresh hxf hz hLz hcap hh' hq' n (d - 1) c_top hc_top.le with ⟨Fdm1, hFdm1⟩
  rcases type1_chain_step hb (fun p : Fin (d - 1) × Fin n × Fin (b - 1) => x_fresh p.2.2)
    (fun p => hxf p.2.2) x_fresh hxf hz hLz (hcap n) (α0 := 0) (α1 := 1) (le_refl 0) zero_le_one Fdm1 with ⟨Ftop, hFtop⟩
  have hc0 : c_top * (β * etaOpt1) ≤ β * etaOpt1 * 1 := by have := min_le_left (1 : ℝ) (β * etaOpt1 * t / h'); nlinarith
  have hc1 : c_top * h' ≤ β * etaOpt1 * t * 1 + β * bOpt1 * 0 := by
    have h1 := (le_div_iff₀ hh').1 (min_le_right (1 : ℝ) (β * etaOpt1 * t / h')); linarith
  have hmono_top : familyWt Fdm1 (fun p => x_fresh p.2.2) (c_top * (β * etaOpt1)) (c_top * h') ≤
      familyWt Fdm1 (fun p => x_fresh p.2.2) (β * etaOpt1 * 1) (β * etaOpt1 * t * 1 + β * bOpt1 * 0) := by
    unfold familyWt
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (wtWord_nonneg (fun p => hxf p.2.2) w)
    exact prod_le_prod_real Finset.univ
      (fun j _ => outWt_nonneg (mul_nonneg hc_top.le (by positivity)) (mul_nonneg hc_top.le hh'.le) _)
      (fun j _ => by unfold outWt; split_ifs <;> assumption)
  have hd_eq : (d - 1) + 1 = d := by omega
  let eTop : (Fin d × Fin n × Fin (b - 1)) ≃ (Fin (d - 1) × Fin n × Fin (b - 1)) ⊕ (Fin n × Fin (b - 1)) :=
    { toFun := fun ⟨i, j, r⟩ => if hi : i.val < d - 1 then Sum.inl (⟨i.val, hi⟩, j, r) else Sum.inr (j, r)
      invFun := fun s => match s with
        | Sum.inl (i, j, r) => (⟨i.val, by omega⟩, j, r)
        | Sum.inr (j, r) => (⟨d - 1, by omega⟩, j, r)
      left_inv := fun ⟨i, j, r⟩ => by
        dsimp only; split_ifs with hi <;> [rfl; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl]
      right_inv := fun s => by cases s with | inl p => rcases p with ⟨i, j, r⟩; simp [i.isLt] | inr p => simp }
  have hx_comp : ∀ p : Fin d × Fin n × Fin (b - 1),
      Sum.elim (fun q : Fin (d - 1) × Fin n × Fin (b - 1) => x_fresh q.2.2)
        (fun q : Fin n × Fin (b - 1) => x_fresh q.2) (eTop p) = x_fresh p.2.2 := fun ⟨i, j, r⟩ => by
    by_cases hi : i.val < d - 1 <;> simp [eTop, hi]
  let xTop : (Fin (d - 1) × Fin n × Fin (b - 1)) ⊕ (Fin n × Fin (b - 1)) → ℝ :=
    Sum.elim (fun q => x_fresh q.2.2) (fun q => x_fresh q.2)
  have ⟨hWcap, hWwt⟩ := Ftop.toCapSet_nonzero xTop
  have ⟨hWcap', hWwt'⟩ := isGenCapSet_reindex (x := xTop) eTop hWcap
  refine ⟨_, hWcap', ?_⟩
  let W' := Finset.image (fun w => w ∘ ⇑eTop) ({w ∈ Ftop.A | ∀ (j : Fin n), Ftop.f w j ≠ 0})
  have hwt_eq : wtSet (fun p : Fin d × Fin n × Fin (b - 1) => x_fresh p.2.2) W' = wtSet (xTop ∘ eTop) W' := by
    congr 1; funext p; exact (hx_comp p).symm
  rw [hwt_eq, hWwt', hWwt]
  have hLz_eq : (1 / Lz ^ d) = (1 / Lz) * (1 / Lz ^ (d - 1)) := by
    have hd_pow : Lz ^ d = Lz * Lz ^ (d - 1) := by conv_lhs => rw [← hd_eq]; rw [pow_succ, mul_comm]
    rw [hd_pow, one_div_mul_one_div]
  calc (1 / Lz ^ d) * (h ^ d) ^ n
      ≤ (1 / Lz ^ d) * (c_top * h' ^ d) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hh.le d) hcd n) (by positivity)
    _ = (1 / Lz) * ((1 / Lz ^ (d - 1)) * (c_top * h' ^ (d - 1 + 1)) ^ n) := by rw [hLz_eq, hd_eq]; ring
    _ ≤ (1 / Lz) * familyWt Fdm1 (fun p => x_fresh p.2.2) (c_top * (β * etaOpt1)) (c_top * h') := mul_le_mul_of_nonneg_left hFdm1 (by positivity)
    _ ≤ (1 / Lz) * familyWt Fdm1 (fun p => x_fresh p.2.2) (β * etaOpt1 * 1) (β * etaOpt1 * t * 1 + β * bOpt1 * 0) :=
        mul_le_mul_of_nonneg_left hmono_top (by positivity)
    _ ≤ _ := hFtop

/-- Sign-flipped grouped-node coloring with an independent output sign `ε : Bool`,
symmetrizing nonzero outputs `{1, 2}` while fixing `0`. -/
noncomputable def signedFlipNodeColor (b : ℕ) (g : NodeCfg b × Bool) (w : Fin b → ZMod 3) :
    Option (ZMod 3) :=
  (flipNodeColor b g.1 w).map fun c => if g.2 then c else -c

lemma signedFlipNodeColor_isSome (b : ℕ) (g : NodeCfg b × Bool) (w : Fin b → ZMod 3) :
    (signedFlipNodeColor b g w).isSome = (flipNodeColor b g.1 w).isSome := by
  unfold signedFlipNodeColor; cases flipNodeColor b g.1 w <;> rfl

lemma signedFlipNodeColor_recovery {b : ℕ} (hb : 7 ≤ b) (g : NodeCfg b × Bool)
    {w1 w2 w3 : Fin b → ZMod 3} {c1 c2 c3 : ZMod 3}
    (h1 : signedFlipNodeColor b g w1 = some c1)
    (h2 : signedFlipNodeColor b g w2 = some c2)
    (h3 : signedFlipNodeColor b g w3 = some c3)
    (hsum : w1 + w2 + w3 = 0)
    (hpi12 : coordSum (flipWord g.1.2 w1) = coordSum (flipWord g.1.2 w2)) :
    c1 + c2 + c3 = 0 ∧ (c1 = c2 → c2 = c3 → w1 = w2 ∧ w2 = w3) := by
  unfold signedFlipNodeColor at h1 h2 h3; rw [Option.map_eq_some_iff] at h1 h2 h3
  rcases h1 with ⟨d1, hd1, rfl⟩; rcases h2 with ⟨d2, hd2, rfl⟩; rcases h3 with ⟨d3, hd3, rfl⟩
  have ⟨hdsum, hdrec⟩ := flipNodeColor_recovery hb g.1 hd1 hd2 hd3 hsum hpi12
  cases hε : g.2 with
  | true => simp only [↓reduceIte]; exact ⟨hdsum, hdrec⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, fun h12 h23 => hdrec (neg_inj.1 h12) (neg_inj.1 h23)⟩
    linear_combination -hdsum

/-- For any single base node (`b ≥ 144`) and any target symbol `c : ZMod 3`, summing
`wtWord x_base u` over `u` and `g : NodeCfg b × Bool` hitting `signedFlipNodeColor b g u = some c`
is at least `(if c = 0 then bOpt1 else (1/2) * etaOpt1 * ∑ x_base) * |NodeCfg b × Bool|`. -/
lemma single_base_node_hit_ge {b : ℕ} (hb : 144 ≤ b)
    (x_base : Fin b → ℝ) (hx : ∀ r, 0 ≤ x_base r) (c : ZMod 3) :
    let t0 := ∑ r : Fin b, x_base r
    (if c = 0 then bOpt1 else (1 / 2 : ℝ) * etaOpt1 * t0) *
        (Fintype.card (NodeCfg b × Bool) : ℝ) ≤
      ∑ u : Fin b → ZMod 3, wtWord x_base u *
        ∑ g : NodeCfg b × Bool, if signedFlipNodeColor b g u = some c then (1 : ℝ) else 0 := by
  classical
  intro t0
  have hcard_prod : (Fintype.card (NodeCfg b × Bool) : ℝ) = 2 * (Fintype.card (NodeCfg b) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool]; push_cast; ring
  by_cases hc0 : c = 0
  · subst hc0
    let AllNZ : Finset (Fin b → ZMod 3) := Finset.univ.filter fun u => ∀ r, u r ≠ 0
    have hAllNZ_wt := sum_wtWord_allNonzero b x_base
    have hinner : ∀ u ∈ AllNZ,
        bOpt1 * (Fintype.card (NodeCfg b × Bool) : ℝ) ≤
          ∑ g : NodeCfg b × Bool, if signedFlipNodeColor b g u = some 0 then (1 : ℝ) else 0 := fun u hu => by
      have hstep := flipNodeColor_allNonzero_wt_ge hb (α0 := 1) (α1 := 0) zero_le_one (le_refl 0) (Finset.mem_filter.1 hu).2
      have heq_opt : ∀ g : NodeCfg b, optOutWt 1 0 (flipNodeColor b g u) =
          if flipNodeColor b g u = some 0 then (1 : ℝ) else 0 := fun g => by
        cases h : flipNodeColor b g u with | none => simp [optOutWt] | some d => simp [optOutWt, outWt]
      simp_rw [heq_opt] at hstep; rw [Fintype.sum_prod_type]
      have hbool : ∀ g : NodeCfg b, (∑ ε : Bool, if signedFlipNodeColor b (g, ε) u = some 0 then (1 : ℝ) else 0) =
          2 * (if flipNodeColor b g u = some 0 then (1 : ℝ) else 0) := fun g => by
        rw [Fintype.sum_bool]; unfold signedFlipNodeColor; cases h : flipNodeColor b g u with
        | none => simp
        | some d =>
          have hneg0 : (-d = (0 : ZMod 3)) ↔ (d = 0) := neg_eq_zero
          by_cases hd : d = 0 <;> [subst hd; skip] <;> simp [*]; norm_num
      simp_rw [hbool, ← Finset.mul_sum]; rw [hcard_prod]; linarith
    have hsub : ∑ u ∈ AllNZ, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some 0 then (1 : ℝ) else 0) ≤
        ∑ u : Fin b → ZMod 3, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some 0 then (1 : ℝ) else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun u =>
        mul_nonneg (wtWord_nonneg hx u) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    simp only [↓reduceIte]
    calc bOpt1 * (Fintype.card (NodeCfg b × Bool) : ℝ)
        = (∑ u ∈ AllNZ, wtWord x_base u) * (bOpt1 * (Fintype.card (NodeCfg b × Bool) : ℝ)) := by rw [hAllNZ_wt, one_mul]
      _ = ∑ u ∈ AllNZ, wtWord x_base u * (bOpt1 * (Fintype.card (NodeCfg b × Bool) : ℝ)) := Finset.sum_mul ..
      _ ≤ ∑ u ∈ AllNZ, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hinner u hu) (wtWord_nonneg hx u)
      _ ≤ _ := hsub
  · let OneZ (r0 : Fin b) : Finset (Fin b → ZMod 3) := Finset.univ.filter fun u => u r0 = 0 ∧ ∀ r, r ≠ r0 → u r ≠ 0
    let OneZAll : Finset (Fin b → ZMod 3) := Finset.univ.biUnion OneZ
    have hOneZAll_wt : ∑ u ∈ OneZAll, wtWord x_base u = t0 := (sum_wtWord_oneZero_eq x_base).2
    have hinner : ∀ u ∈ OneZAll,
        ((1 / 2 : ℝ) * etaOpt1) * (Fintype.card (NodeCfg b × Bool) : ℝ) ≤
          ∑ g : NodeCfg b × Bool, if signedFlipNodeColor b g u = some c then (1 : ℝ) else 0 := fun u hu => by
      rcases Finset.mem_biUnion.1 hu with ⟨r0, _, hr0⟩; have ⟨hu0, hune⟩ := (Finset.mem_filter.1 hr0).2
      have hz1 : (zeroSet u).card = 1 := by
        have hzs : zeroSet u = {r0} := by
          ext r; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => by by_contra hne; exact hune r hne h, fun h => h ▸ hu0⟩
        rw [hzs, Finset.card_singleton]
      have hstep := flipNodeColor_oneZero_wt_ge hb (α0 := 0) (α1 := 1) (le_refl 0) zero_le_one hz1
      rw [Fintype.sum_prod_type]
      have hbool : ∀ g : NodeCfg b, (∑ ε : Bool, if signedFlipNodeColor b (g, ε) u = some c then (1 : ℝ) else 0) =
          optOutWt 0 1 (flipNodeColor b g u) := fun g => by
        rw [Fintype.sum_bool]; unfold signedFlipNodeColor; cases h : flipNodeColor b g u with
        | none => simp [optOutWt]
        | some d =>
          simp only [Option.map_some, Option.some.injEq, optOutWt, outWt]
          have h10 : (1 : ZMod 3) ≠ 0 := by decide
          have h20 : (2 : ZMod 3) ≠ 0 := by decide
          have h01 : (0 : ZMod 3) ≠ 1 := by decide
          have h02 : (0 : ZMod 3) ≠ 2 := by decide
          have h12 : (1 : ZMod 3) ≠ 2 := by decide
          have h21 : (2 : ZMod 3) ≠ 1 := by decide
          have hn1 : -(1 : ZMod 3) = 2 := by decide
          have hn2 : -(2 : ZMod 3) = 1 := by decide
          rcases zmod3_cases c with rfl | rfl | rfl
          · exact absurd rfl hc0
          · rcases zmod3_cases d with rfl | rfl | rfl <;> simp [h01, h10, h20, h21, hn1, hn2]
          · rcases zmod3_cases d with rfl | rfl | rfl <;> simp [h02, h10, h20, h12, hn1, hn2]
      simp_rw [hbool]; rw [hcard_prod]; linarith
    have hsub : ∑ u ∈ OneZAll, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some c then (1 : ℝ) else 0) ≤
        ∑ u : Fin b → ZMod 3, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some c then (1 : ℝ) else 0) :=
      Finset.sum_le_univ_sum_of_nonneg fun u =>
        mul_nonneg (wtWord_nonneg hx u) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    simp only [hc0, ↓reduceIte]
    calc (1 / 2 : ℝ) * etaOpt1 * t0 * (Fintype.card (NodeCfg b × Bool) : ℝ)
        = (∑ u ∈ OneZAll, wtWord x_base u) * (((1 / 2 : ℝ) * etaOpt1) * (Fintype.card (NodeCfg b × Bool) : ℝ)) := by
            rw [hOneZAll_wt]; ring
      _ = ∑ u ∈ OneZAll, wtWord x_base u * (((1 / 2 : ℝ) * etaOpt1) * (Fintype.card (NodeCfg b × Bool) : ℝ)) := Finset.sum_mul ..
      _ ≤ ∑ u ∈ OneZAll, wtWord x_base u * ∑ g : NodeCfg b × Bool, (if signedFlipNodeColor b g u = some c then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hinner u hu) (wtWord_nonneg hx u)
      _ ≤ _ := hsub

/-- **Parallel base-node pullback**: pulls ANY outer cap set `W_out ⊆ (Fin m ⊕ ι_rest → ZMod 3)`
through `m` parallel signed base nodes of degree `b ≥ 144`, replacing each `Fin m` coordinate of
weight `R0 = β * B / U0` by `b` fresh coordinates `x_base` (with `U0 = β * η * ∑ x_base`) and
multiplying total weight by `(1 / Lz) * U0 ^ m`! -/
theorem base_node_pullback {b m : ℕ} {ι_rest : Type*} [Fintype ι_rest]
    (hb : 144 ≤ b)
    (x_base : Fin b → ℝ) (hxb : ∀ r, 0 ≤ x_base r) (ht0_pos : 0 < ∑ r : Fin b, x_base r)
    (x_rest : ι_rest → ℝ) (hxr : ∀ i, 0 ≤ x_rest i)
    {z Lz : ℝ} (hz : 0 < z) (_hLz : 0 < Lz) (hcap : z ^ m / Lz ≤ (maxCapSet m : ℝ))
    {W_out : Finset (Fin m ⊕ ι_rest → ZMod 3)} (hW : IsGenCapSet W_out) :
    let β := z / 3
    let U0 := β * etaOpt1 * (∑ r : Fin b, x_base r)
    let R0 := β * bOpt1 / U0
    ∃ W_in : Finset ((Fin m × Fin b) ⊕ ι_rest → ZMod 3),
      IsGenCapSet W_in ∧
      (1 / Lz) * U0 ^ m * wtSet (Sum.elim (fun _ : Fin m => R0) x_rest) W_out ≤
        wtSet (Sum.elim (fun p : Fin m × Fin b => x_base p.2) x_rest) W_in := by
  classical
  intro β U0 R0
  have hβ : 0 < β := by dsimp [β]; linarith
  have hη : 0 < etaOpt1 := by unfold etaOpt1; positivity
  have hU0 : 0 < U0 := by dsimp [U0]; positivity
  rcases exists_maxGenCapSet (Fin m) with ⟨Cm, hCm_cap, hCm_card⟩; rw [Fintype.card_fin] at hCm_card
  let Ω := (Fin m → NodeCfg b × Bool) × (Fin m → ZMod 3)
  let mkSet (ω : Ω) : Finset ((Fin m × Fin b) ⊕ ι_rest → ZMod 3) :=
    let g := ω.1; let tr := ω.2
    Finset.univ.filter fun v =>
      (∀ j : Fin m, (signedFlipNodeColor b (g j) (fun r => v (Sum.inl (j, r)))).isSome) ∧
      (fun j : Fin m => coordSum (flipWord (g j).1.2 (fun r => v (Sum.inl (j, r))))) - tr ∈ Cm ∧
      Sum.elim (fun j : Fin m => (signedFlipNodeColor b (g j) (fun r => v (Sum.inl (j, r)))).getD 0)
               (fun k : ι_rest => v (Sum.inr k)) ∈ W_out
  have hmk_cap : ∀ ω : Ω, IsGenCapSet (mkSet ω) := fun ⟨g, tr⟩ v1 hv1 v2 hv2 v3 hv3 hsum => by
    rw [Finset.mem_filter] at hv1 hv2 hv3
    rcases hv1.2 with ⟨hacc1, htr1, hout1⟩; rcases hv2.2 with ⟨hacc2, htr2, hout2⟩; rcases hv3.2 with ⟨hacc3, htr3, hout3⟩
    have hu_sum : ∀ j : Fin m, (fun r => v1 (Sum.inl (j, r))) + (fun r => v2 (Sum.inl (j, r))) +
        (fun r => v3 (Sum.inl (j, r))) = 0 := fun j => funext fun r => by
      simpa [Pi.add_apply] using congrFun hsum (Sum.inl (j, r))
    have hpi_sum :
        ((fun j => coordSum (flipWord (g j).1.2 (fun r => v1 (Sum.inl (j, r))))) - tr) +
        ((fun j => coordSum (flipWord (g j).1.2 (fun r => v2 (Sum.inl (j, r))))) - tr) +
        ((fun j => coordSum (flipWord (g j).1.2 (fun r => v3 (Sum.inl (j, r))))) - tr) = 0 := funext fun j => by
      have hj_flip : flipWord (g j).1.2 (fun r => v1 (Sum.inl (j, r))) +
          flipWord (g j).1.2 (fun r => v2 (Sum.inl (j, r))) +
          flipWord (g j).1.2 (fun r => v3 (Sum.inl (j, r))) = 0 := by
        rw [← flipWord_add, ← flipWord_add, hu_sum j, flipWord_zero]
      have hcs : coordSum (flipWord (g j).1.2 (fun r => v1 (Sum.inl (j, r)))) +
          coordSum (flipWord (g j).1.2 (fun r => v2 (Sum.inl (j, r)))) +
          coordSum (flipWord (g j).1.2 (fun r => v3 (Sum.inl (j, r)))) = 0 := by
        unfold coordSum; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun r _ => by simpa [Pi.add_apply] using congrFun hj_flip r
      have h3tr := zmod3_add_self_three (tr j)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; linear_combination hcs - h3tr
    have ⟨hp12, _⟩ := hCm_cap _ htr1 _ htr2 _ htr3 hpi_sum
    have hpi12 : ∀ j : Fin m, coordSum (flipWord (g j).1.2 (fun r => v1 (Sum.inl (j, r)))) =
        coordSum (flipWord (g j).1.2 (fun r => v2 (Sum.inl (j, r)))) := fun j => by
      have hj := congrFun hp12 j
      simp only [Pi.sub_apply] at hj
      exact sub_left_inj.1 hj
    have hnode : ∀ j : Fin m,
        (signedFlipNodeColor b (g j) (fun r => v1 (Sum.inl (j, r)))).getD 0 +
        (signedFlipNodeColor b (g j) (fun r => v2 (Sum.inl (j, r)))).getD 0 +
        (signedFlipNodeColor b (g j) (fun r => v3 (Sum.inl (j, r)))).getD 0 = 0 ∧
        ((signedFlipNodeColor b (g j) (fun r => v1 (Sum.inl (j, r)))).getD 0 =
          (signedFlipNodeColor b (g j) (fun r => v2 (Sum.inl (j, r)))).getD 0 →
         (signedFlipNodeColor b (g j) (fun r => v2 (Sum.inl (j, r)))).getD 0 =
          (signedFlipNodeColor b (g j) (fun r => v3 (Sum.inl (j, r)))).getD 0 →
         (fun r => v1 (Sum.inl (j, r))) = (fun r => v2 (Sum.inl (j, r))) ∧
         (fun r => v2 (Sum.inl (j, r))) = (fun r => v3 (Sum.inl (j, r)))) := fun j => by
      rcases Option.isSome_iff_exists.1 (hacc1 j) with ⟨c1, hc1⟩
      rcases Option.isSome_iff_exists.1 (hacc2 j) with ⟨c2, hc2⟩
      rcases Option.isSome_iff_exists.1 (hacc3 j) with ⟨c3, hc3⟩
      rw [hc1, hc2, hc3]; simp only [Option.getD_some]
      exact signedFlipNodeColor_recovery (by omega) (g j) hc1 hc2 hc3 (hu_sum j) (hpi12 j)
    have hout_sum :
        Sum.elim (fun j => (signedFlipNodeColor b (g j) (fun r => v1 (Sum.inl (j, r)))).getD 0) (fun k => v1 (Sum.inr k)) +
        Sum.elim (fun j => (signedFlipNodeColor b (g j) (fun r => v2 (Sum.inl (j, r)))).getD 0) (fun k => v2 (Sum.inr k)) +
        Sum.elim (fun j => (signedFlipNodeColor b (g j) (fun r => v3 (Sum.inl (j, r)))).getD 0) (fun k => v3 (Sum.inr k)) = 0 :=
      funext fun s => by cases s with | inl j => exact (hnode j).1 | inr k => simpa [Pi.add_apply] using congrFun hsum (Sum.inr k)
    have ⟨hw12, hw23⟩ := hW _ hout1 _ hout2 _ hout3 hout_sum
    have hu_eq := fun j => (hnode j).2 (by simpa using congrFun hw12 (Sum.inl j)) (by simpa using congrFun hw23 (Sum.inl j))
    refine ⟨funext fun s => ?_, funext fun s => ?_⟩
    · cases s with | inl p => exact congrFun (hu_eq p.1).1 p.2 | inr k => simpa using congrFun hw12 (Sum.inr k)
    · cases s with | inl p => exact congrFun (hu_eq p.1).2 p.2 | inr k => simpa using congrFun hw23 (Sum.inr k)
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, ZMod.card]
    exact Nat.mul_pos (pow_pos (Nat.mul_pos (card_nodeCfg_pos b) (by omega)) m) (by positivity)
  let xIn := Sum.elim (fun p : Fin m × Fin b => x_base p.2) x_rest
  let xOut := Sum.elim (fun _ : Fin m => R0) x_rest
  suffices havg : ((1 / Lz) * U0 ^ m * wtSet xOut W_out) * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, wtSet xIn (mkSet ω) by
    rcases exists_ge_of_avg_ge hΩ_pos havg with ⟨ω, hω⟩; exact ⟨mkSet ω, hmk_cap ω, hω⟩
  let eSplit : ((Fin m × Fin b) ⊕ ι_rest → ZMod 3) ≃ (Fin m → Fin b → ZMod 3) × (ι_rest → ZMod 3) :=
    { toFun := fun v => (fun j r => v (Sum.inl (j, r)), fun k => v (Sum.inr k))
      invFun := fun p => Sum.elim (fun q => p.1 q.1 q.2) p.2
      left_inv := fun v => funext fun s => by cases s <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hwt_split : ∀ (u : Fin m → Fin b → ZMod 3) (r : ι_rest → ZMod 3),
      wtWord xIn (eSplit.symm (u, r)) = (∏ j : Fin m, wtWord x_base (u j)) * wtWord x_rest r := fun u r => by
    unfold wtWord xIn eSplit; rw [Fintype.prod_sum_type, Fintype.prod_prod_type]; rfl
  have hmk_eq : ∀ ω : Ω, wtSet xIn (mkSet ω) =
      ∑ w ∈ W_out, wtWord x_rest (w ∘ Sum.inr) * ∑ u : Fin m → Fin b → ZMod 3,
        (if (fun j : Fin m => coordSum (flipWord (ω.1 j).1.2 (u j))) - ω.2 ∈ Cm then (1 : ℝ) else 0) *
        ∏ j : Fin m, (wtWord x_base (u j) *
          if signedFlipNodeColor b (ω.1 j) (u j) = some (w (Sum.inl j)) then (1 : ℝ) else 0) := by
    intro ⟨g, tr⟩; unfold wtSet
    rw [Finset.sum_filter, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
    have hstep1 :
        (∑ u : Fin m → Fin b → ZMod 3, ∑ rest : ι_rest → ZMod 3,
          if (∀ j : Fin m, (signedFlipNodeColor b (g j) (u j)).isSome) ∧
              (fun j : Fin m => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm ∧
              Sum.elim (fun j : Fin m => (signedFlipNodeColor b (g j) (u j)).getD 0) rest ∈ W_out
          then wtWord xIn (eSplit.symm (u, rest)) else 0) =
        ∑ u : Fin m → Fin b → ZMod 3, ∑ rest : ι_rest → ZMod 3,
          ∑ w ∈ W_out, (if w ∘ Sum.inr = rest then (1 : ℝ) else 0) * wtWord x_rest (w ∘ Sum.inr) *
            ((if (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm then (1 : ℝ) else 0) *
             ∏ j : Fin m, (wtWord x_base (u j) *
               if signedFlipNodeColor b (g j) (u j) = some (w (Sum.inl j)) then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun rest _ => ?_
      rw [hwt_split]
      by_cases hcond : (∀ j, (signedFlipNodeColor b (g j) (u j)).isSome) ∧
          (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm
      · rcases hcond with ⟨hacc, htr⟩
        let w0 : Fin m ⊕ ι_rest → ZMod 3 := Sum.elim (fun j => (signedFlipNodeColor b (g j) (u j)).getD 0) rest
        have hterm_zero : ∀ w ∈ W_out, w ≠ w0 →
            (if w ∘ Sum.inr = rest then (1 : ℝ) else 0) * wtWord x_rest (w ∘ Sum.inr) *
              ((if (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm then (1 : ℝ) else 0) *
               ∏ j : Fin m, (wtWord x_base (u j) *
                 if signedFlipNodeColor b (g j) (u j) = some (w (Sum.inl j)) then (1 : ℝ) else 0)) = 0 := fun w _ hne => by
          by_cases hR : w ∘ Sum.inr = rest
          · have hL : ∃ j : Fin m, w (Sum.inl j) ≠ (signedFlipNodeColor b (g j) (u j)).getD 0 := by
              by_contra hall; push Not at hall; apply hne; funext s
              cases s with | inl j => exact hall j | inr k => exact congrFun hR k
            rcases hL with ⟨j0, hj0⟩
            have hne_opt : signedFlipNodeColor b (g j0) (u j0) ≠ some (w (Sum.inl j0)) := by
              rcases Option.isSome_iff_exists.1 (hacc j0) with ⟨c, hc⟩
              rw [hc] at hj0 ⊢; simp only [Option.getD_some] at hj0
              intro heq; exact hj0 (Option.some.inj heq).symm
            rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hne_opt]), mul_zero, mul_zero]
          · simp [hR]
        by_cases hw0 : w0 ∈ W_out
        · rw [Finset.sum_eq_single w0 hterm_zero (fun h => absurd hw0 h)]
          simp only [hacc, htr, show Sum.elim (fun j => (signedFlipNodeColor b (g j) (u j)).getD 0) rest ∈ W_out from hw0,
            and_self, ↓reduceIte]
          have hL0 : ∀ j : Fin m, signedFlipNodeColor b (g j) (u j) = some (w0 (Sum.inl j)) := fun j => by
            rcases Option.isSome_iff_exists.1 (hacc j) with ⟨c, hc⟩; simp [w0, hc]
          simp [show w0 ∘ Sum.inr = rest from rfl, hL0, mul_comm]
        · rw [ite_eq_right_iff.2 (fun h => absurd h.2.2 hw0)]
          exact (Finset.sum_eq_zero fun w hw => hterm_zero w hw fun he => hw0 (he ▸ hw)).symm
      · have hnot : ¬((∀ j, (signedFlipNodeColor b (g j) (u j)).isSome) ∧
            (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm ∧
            Sum.elim (fun j => (signedFlipNodeColor b (g j) (u j)).getD 0) rest ∈ W_out) := by tauto
        simp only [hnot, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun w _ => ?_
        by_cases htr : (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm
        · have hnot_acc : ¬∀ j, (signedFlipNodeColor b (g j) (u j)).isSome := fun ha => hcond ⟨ha, htr⟩
          push Not at hnot_acc; rcases hnot_acc with ⟨j0, hj0⟩
          rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [Option.not_isSome_iff_eq_none.1 hj0]), mul_zero, mul_zero]
        · simp [htr]
    dsimp only [mkSet]; refine hstep1.trans ?_
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ι_rest → ZMod 3))) (t := W_out)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (w ∘ Sum.inr)] <;> [simp; (intro _ _ hne; simp [hne.symm]); (intro h; exact absurd (Finset.mem_univ _) h)]
  simp_rw [hmk_eq]; rw [Finset.sum_comm]; unfold wtSet; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  let Fval (j : Fin m) (u_j : Fin b → ZMod 3) (g_j : NodeCfg b × Bool) : ℝ :=
    wtWord x_base u_j * if signedFlipNodeColor b g_j u_j = some (w (Sum.inl j)) then (1 : ℝ) else 0
  have hfac := node_coordSum_tr_factor Cm (fun j (g_j : NodeCfg b × Bool) u_j => coordSum (flipWord g_j.1.2 u_j)) Fval
  change _ ≤ wtWord x_rest (w ∘ Sum.inr) * ∑ g : Fin m → NodeCfg b × Bool, ∑ tr : Fin m → ZMod 3,
    ∑ u : Fin m → Fin b → ZMod 3,
      (if (fun j => coordSum (flipWord (g j).1.2 (u j))) - tr ∈ Cm then (1 : ℝ) else 0) * ∏ j : Fin m, Fval j (u j) (g j)
  rw [hfac]
  have hprod_ge :
      (∏ j : Fin m, if w (Sum.inl j) = 0 then bOpt1 else (1 / 2 : ℝ) * etaOpt1 * (∑ r : Fin b, x_base r)) *
        (Fintype.card (NodeCfg b × Bool) : ℝ) ^ m ≤
      ∏ j : Fin m, ∑ u_j : Fin b → ZMod 3, ∑ g_j : NodeCfg b × Bool, Fval j u_j g_j := by
    have hpow : (Fintype.card (NodeCfg b × Bool) : ℝ) ^ m = ∏ _j : Fin m, (Fintype.card (NodeCfg b × Bool) : ℝ) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine prod_le_prod_real Finset.univ (fun j _ => mul_nonneg (by split_ifs <;> [unfold bOpt1; skip] <;> positivity)
      (Nat.cast_nonneg _)) fun j _ => by simp_rw [Fval, ← Finset.mul_sum]; exact single_base_node_hit_ge hb x_base hxb (w (Sum.inl j))
  have hbeta_mul :
      β ^ m * ∏ j : Fin m, (if w (Sum.inl j) = 0 then bOpt1 else (1 / 2 : ℝ) * etaOpt1 * (∑ r : Fin b, x_base r)) =
      U0 ^ m * wtWord (fun _ : Fin m => R0) (w ∘ Sum.inl) := by
    have hp1 : β ^ m = ∏ _j : Fin m, β := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp2 : U0 ^ m = ∏ _j : Fin m, U0 := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold wtWord; rw [hp1, hp2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_; simp only [Function.comp_apply, wtSym]
    split_ifs <;> [dsimp only [R0]; dsimp only [U0]] <;> [field_simp [hU0.ne']; ring]
  have hwt_out : wtWord xOut w = wtWord (fun _ : Fin m => R0) (w ∘ Sum.inl) * wtWord x_rest (w ∘ Sum.inr) := by
    unfold wtWord xOut; rw [Fintype.prod_sum_type]; rfl
  have hcard_Ω : (Fintype.card Ω : ℝ) = (Fintype.card (NodeCfg b × Bool) : ℝ) ^ m * (3 : ℝ) ^ m := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; rfl
  have hCm_ge : (1 / Lz) * β ^ m * (3 : ℝ) ^ m ≤ (Cm.card : ℝ) := by
    rw [hCm_card, mul_assoc, show β ^ m * (3 : ℝ) ^ m = z ^ m by rw [← mul_pow]; dsimp only [β]; ring, one_div, inv_mul_eq_div]
    exact hcap
  have hprod_nn : 0 ≤ ∏ j : Fin m, (if w (Sum.inl j) = 0 then bOpt1 else (1 / 2 : ℝ) * etaOpt1 * (∑ r : Fin b, x_base r)) :=
    Finset.prod_nonneg fun j _ => by split_ifs <;> [unfold bOpt1; skip] <;> positivity
  have hstep := mul_le_mul hCm_ge hprod_ge (mul_nonneg hprod_nn (pow_nonneg (Nat.cast_nonneg _) m)) (Nat.cast_nonneg _)
  calc (1 / Lz) * U0 ^ m * wtWord xOut w * (Fintype.card Ω : ℝ)
      = wtWord x_rest (w ∘ Sum.inr) * ((1 / Lz) * (U0 ^ m * wtWord (fun _ => R0) (w ∘ Sum.inl)) *
          ((Fintype.card (NodeCfg b × Bool) : ℝ) ^ m * (3 : ℝ) ^ m)) := by rw [hwt_out, hcard_Ω]; ring
    _ = wtWord x_rest (w ∘ Sum.inr) * (((1 / Lz) * β ^ m * (3 : ℝ) ^ m) *
          ((∏ j : Fin m, if w (Sum.inl j) = 0 then bOpt1 else (1 / 2 : ℝ) * etaOpt1 * (∑ r : Fin b, x_base r)) *
            (Fintype.card (NodeCfg b × Bool) : ℝ) ^ m)) := by rw [← hbeta_mul]; ring
    _ ≤ wtWord x_rest (w ∘ Sum.inr) * ((Cm.card : ℝ) * ∏ j : Fin m, ∑ u_j : Fin b → ZMod 3, ∑ g_j : NodeCfg b × Bool, Fval j u_j g_j) :=
        mul_le_mul_of_nonneg_left hstep (wtWord_nonneg hxr _)

/-- Shared helper: reindex a `Fin d × Fin n × Fin (a + b)` Type-1 chain into
`Fin (a * d * n) ⊕ Fin (b * d * n)` splitting `x_fresh` into `(xa, xb)`. -/
private lemma type1_chain_reindex_two {a b d n : ℕ} (xa xb : ℝ)
    {W0 : Finset (Fin d × Fin n × Fin ((a + b + 1) - 1) → ZMod 3)} (hW0 : IsGenCapSet W0) :
    let x_fresh : Fin ((a + b + 1) - 1) → ℝ := fun r => if r.val < a then xa else xb
    ∃ W : Finset (Fin (a * d * n) ⊕ Fin (b * d * n) → ZMod 3),
      IsGenCapSet W ∧
      wtSet (Sum.elim (fun _ => xa) (fun _ => xb)) W =
        wtSet (fun p : Fin d × Fin n × Fin ((a + b + 1) - 1) => x_fresh p.2.2) W0 := by
  classical
  intro x_fresh
  let eA := equivFinMul3 a d n
  let eB := equivFinMul3 b d n
  let eSum : Fin a ⊕ Fin b ≃ Fin ((a + b + 1) - 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let eFull : Fin (a * d * n) ⊕ Fin (b * d * n) ≃ Fin d × Fin n × Fin ((a + b + 1) - 1) :=
    (Equiv.sumCongr eA eB).trans
      { toFun := fun s => match s with
          | Sum.inl (i, j, r) => (i, j, eSum (Sum.inl r))
          | Sum.inr (i, j, r) => (i, j, eSum (Sum.inr r))
        invFun := fun (i, j, r) => match eSum.symm r with
          | Sum.inl r1 => Sum.inl (i, j, r1)
          | Sum.inr r2 => Sum.inr (i, j, r2)
        left_inv := fun s => by cases s <;> simp
        right_inv := fun ⟨i, j, r⟩ => by
          dsimp only; have hinv := eSum.apply_symm_apply r
          cases hr : eSum.symm r with
          | inl r1 => rw [hr] at hinv; exact Prod.ext rfl (Prod.ext rfl hinv)
          | inr r2 => rw [hr] at hinv; exact Prod.ext rfl (Prod.ext rfl hinv) }
  have hx_eq : (fun p : Fin d × Fin n × Fin ((a + b + 1) - 1) => x_fresh p.2.2) ∘ eFull =
      Sum.elim (fun _ => xa) (fun _ => xb) := by
    funext s; cases s with
    | inl k =>
      dsimp only [Function.comp_apply, eFull, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.elim_inl, x_fresh, eSum, finSumFinEquiv, finCongr]
      simp [(eA k).2.2.isLt]
    | inr k =>
      dsimp only [Function.comp_apply, eFull, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.elim_inr, x_fresh, eSum, finSumFinEquiv, finCongr]
      have hge : ¬(a + (eB k).2.2.val < a) := by omega
      simp [hge]
  have ⟨hWcap, hWwt⟩ := isGenCapSet_reindex (x := fun p => x_fresh p.2.2) eFull hW0
  refine ⟨_, hWcap, ?_⟩
  rw [← hx_eq, hWwt]

/-- **Type-1 ray `(137, 6)`** from `b = 144` (`137` `x`-coords + `6` `y`-coords). -/
theorem ray1_137_6_exists
    {x y z Lz p q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (h1 : (p ^ 137 * q ^ 6) ^ 2 <
      (z / 3 * etaOpt1 * (137 * x + 6 * y)) * (p ^ 137 * q ^ 6) +
      (z / 3) ^ 2 * etaOpt1 * bOpt1) :
    ∃ d1 : ℕ, 1 ≤ d1 ∧ ∃ c1 : ℝ, 0 < c1 ∧ ∀ n : ℕ,
      ∃ W : Finset (Fin (137 * d1 * n) ⊕ Fin (6 * d1 * n) → ZMod 3),
        IsGenCapSet W ∧
        c1 * p ^ (137 * d1 * n) * q ^ (6 * d1 * n) ≤
          wtSet (Sum.elim (fun _ => x) (fun _ => y)) W := by
  classical
  let x_fresh : Fin (144 - 1) → ℝ := fun r => if r.val < 137 then x else y
  have hxf : ∀ r, 0 ≤ x_fresh r := fun r => by dsimp [x_fresh]; split_ifs <;> linarith
  have hsum_xf : ∑ r : Fin (144 - 1), x_fresh r = 137 * x + 6 * y := by
    simpa [x_fresh] using sum_ite_lt_fin 137 6 x y
  rcases type1_chain_exists (b := 144) (le_refl 144) x_fresh hxf (by rw [hsum_xf]; positivity)
    hz hLz hcap (h := p ^ 137 * q ^ 6) (by positivity) (by rwa [hsum_xf]) with ⟨d1, hd1, hchain⟩
  refine ⟨d1, hd1, 1 / Lz ^ d1, by positivity, fun n => ?_⟩
  rcases hchain n with ⟨W0, hW0_cap, hW0_wt⟩
  rcases type1_chain_reindex_two (a := 137) (b := 6) (d := d1) (n := n) x y hW0_cap with ⟨W, hW_cap, hW_wt⟩
  refine ⟨W, hW_cap, ?_⟩
  rw [hW_wt]
  calc (1 / Lz ^ d1) * p ^ (137 * d1 * n) * q ^ (6 * d1 * n)
      = (1 / Lz ^ d1) * ((p ^ 137 * q ^ 6) ^ d1) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
            show 137 * d1 * n = 137 * (d1 * n) by ring, show 6 * d1 * n = 6 * (d1 * n) by ring]; ring
    _ ≤ _ := hW0_wt

/-- **Type-2 ray `(9, 718)`** from `b = 183 → 182` (`3` base-183 nodes into `b = 182` chain). -/
theorem ray2_9_718_exists
    {x y z Lz p q : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hLz : 0 < Lz)
    (hcap : ∀ g : ℕ, z ^ g / Lz ≤ (maxCapSet g : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (h2 : let β := z / 3
      let U0 := β * etaOpt1 * (3 * x + 180 * y)
      let R0 := β * bOpt1 / U0
      ((p ^ 9 * q ^ 718) / U0 ^ 3) ^ 2 <
        (β * etaOpt1 * (3 * R0 + 178 * y)) * ((p ^ 9 * q ^ 718) / U0 ^ 3) +
        β ^ 2 * etaOpt1 * bOpt1) :
    ∃ d2 : ℕ, 1 ≤ d2 ∧ ∃ c2 : ℝ, 0 < c2 ∧ ∀ n : ℕ,
      ∃ W : Finset (Fin (9 * d2 * n) ⊕ Fin (718 * d2 * n) → ZMod 3),
        IsGenCapSet W ∧
        c2 * p ^ (9 * d2 * n) * q ^ (718 * d2 * n) ≤
          wtSet (Sum.elim (fun _ => x) (fun _ => y)) W := by
  classical
  set β := z / 3; set U0 := β * etaOpt1 * (3 * x + 180 * y); set R0 := β * bOpt1 / U0
  have hβ : 0 < β := by dsimp [β]; linarith
  have hη : 0 < etaOpt1 := by unfold etaOpt1; positivity
  have hB : 0 < bOpt1 := by unfold bOpt1; positivity
  have hU0 : 0 < U0 := by dsimp [U0]; positivity
  let x_out : Fin (182 - 1) → ℝ := fun r => if r.val < 3 then R0 else y
  have hxo : ∀ r, 0 ≤ x_out r := fun r => by dsimp [x_out]; split_ifs <;> positivity
  have hsum_xo : ∑ r : Fin (182 - 1), x_out r = 3 * R0 + 178 * y := by
    simpa [x_out] using sum_ite_lt_fin 3 178 R0 y
  rcases type1_chain_exists (b := 182) (by omega) x_out hxo (by rw [hsum_xo]; positivity)
    hz hLz hcap (h := (p ^ 9 * q ^ 718) / U0 ^ 3) (by positivity) (by rw [hsum_xo]; exact h2) with
    ⟨d2, hd2, hchain⟩
  let x_base : Fin 183 → ℝ := fun r => if r.val < 3 then x else y
  have hxb : ∀ r, 0 ≤ x_base r := fun r => by dsimp [x_base]; split_ifs <;> linarith
  have hsum_xb : ∑ r : Fin 183, x_base r = 3 * x + 180 * y := by
    simpa [x_base] using sum_ite_lt_fin 3 180 x y
  refine ⟨d2, hd2, 1 / Lz ^ (d2 + 1), by positivity, fun n => ?_⟩
  rcases hchain n with ⟨W0, hW0_cap, hW0_wt⟩
  rcases type1_chain_reindex_two (a := 3) (b := 178) (d := d2) (n := n) R0 y hW0_cap with
    ⟨Wout, hWout_cap, hWout_wt⟩
  rcases base_node_pullback (b := 183) (m := 3 * d2 * n) (by omega)
    x_base hxb (by rw [hsum_xb]; positivity) (fun _ : Fin (178 * d2 * n) => y) (fun _ => hy.le)
    hz hLz (hcap (3 * d2 * n)) hWout_cap with ⟨Win, hWin_cap, hWin_wt⟩
  let e183 : Fin 3 ⊕ Fin 180 ≃ Fin 183 := finSumFinEquiv
  let eBaseSplit : Fin (3 * d2 * n) × Fin 183 ≃
      (Fin (3 * d2 * n) × Fin 3) ⊕ (Fin (3 * d2 * n) × Fin 180) :=
    { toFun := fun (i, r) => match e183.symm r with
        | Sum.inl r1 => Sum.inl (i, r1) | Sum.inr r2 => Sum.inr (i, r2)
      invFun := fun s => match s with
        | Sum.inl (i, r1) => (i, e183 (Sum.inl r1)) | Sum.inr (i, r2) => (i, e183 (Sum.inr r2))
      left_inv := fun ⟨i, r⟩ => by
        dsimp only; have hinv := e183.apply_symm_apply r
        cases hr : e183.symm r with
        | inl r1 => rw [hr] at hinv; exact Prod.ext rfl hinv
        | inr r2 => rw [hr] at hinv; exact Prod.ext rfl hinv
      right_inv := fun s => by cases s <;> simp }
  let eA : Fin (9 * d2 * n) ≃ Fin (3 * d2 * n) × Fin 3 :=
    (finCongr (by ring : 9 * d2 * n = (3 * d2 * n) * 3)).trans finProdFinEquiv.symm
  let eB : Fin (718 * d2 * n) ≃ (Fin (3 * d2 * n) × Fin 180) ⊕ Fin (178 * d2 * n) :=
    (finCongr (by ring : 718 * d2 * n = (3 * d2 * n) * 180 + 178 * d2 * n)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
  let eFinal : Fin (9 * d2 * n) ⊕ Fin (718 * d2 * n) ≃
      (Fin (3 * d2 * n) × Fin 183) ⊕ Fin (178 * d2 * n) :=
    (Equiv.sumCongr eA eB).trans ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr eBaseSplit.symm (Equiv.refl _)))
  have hx_final_eq : Sum.elim (fun p : Fin (3 * d2 * n) × Fin 183 => x_base p.2)
      (fun _ : Fin (178 * d2 * n) => y) ∘ eFinal =
      Sum.elim (fun _ : Fin (9 * d2 * n) => x) (fun _ : Fin (718 * d2 * n) => y) := by
    funext s; cases s with
    | inl k =>
      dsimp only [Function.comp_apply, eFinal, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumAssoc_symm_apply_inl, eBaseSplit, Equiv.coe_fn_symm_mk, Sum.elim_inl, x_base, e183, finSumFinEquiv]
      simp [(eA k).2.isLt]
    | inr k =>
      simp only [Function.comp_apply, eFinal, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
      cases hbk : eB k with
      | inl q =>
        simp only [Equiv.sumAssoc_symm_apply_inr_inl, Sum.map_inl, eBaseSplit, Equiv.coe_fn_symm_mk,
          Sum.elim_inl, x_base, e183, finSumFinEquiv, Equiv.coe_fn_mk]
        simp [show ¬(3 + q.2.val < 3) by omega]
      | inr q => simp only [Equiv.sumAssoc_symm_apply_inr_inr, Sum.map_inr, Sum.elim_inr, Equiv.refl_apply]
  have ⟨hWfin_cap, hWfin_wt⟩ := isGenCapSet_reindex
    (x := Sum.elim (fun p : Fin (3 * d2 * n) × Fin 183 => x_base p.2) (fun _ => y)) eFinal hWin_cap
  refine ⟨_, hWfin_cap, ?_⟩
  rw [← hx_final_eq, hWfin_wt]; simp only [hsum_xb] at hWin_wt
  rw [hWout_wt] at hWin_wt
  have hpow_alg :
      (1 / Lz ^ (d2 + 1)) * p ^ (9 * d2 * n) * q ^ (718 * d2 * n) =
      (1 / Lz) * U0 ^ (3 * d2 * n) * ((1 / Lz ^ d2) * (((p ^ 9 * q ^ 718) / U0 ^ 3) ^ d2) ^ n) := by
    have hU0_ne : U0 ≠ 0 := hU0.ne'; have hLz_ne : Lz ≠ 0 := hLz.ne'
    simp only [div_pow, mul_pow, ← pow_mul]
    rw [pow_succ Lz d2, show 3 * d2 * n = 3 * (d2 * n) by ring, show 9 * d2 * n = 9 * (d2 * n) by ring,
      show 718 * d2 * n = 718 * (d2 * n) by ring]
    field_simp [hU0_ne, hLz_ne]
  rw [hpow_alg]
  exact le_trans (mul_le_mul_of_nonneg_left hW0_wt (by positivity)) hWin_wt

end

end C4aCapSet
