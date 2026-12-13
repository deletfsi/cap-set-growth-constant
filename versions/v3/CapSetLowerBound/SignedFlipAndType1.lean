module

public import CapSetLowerBound.GenCapAndFiberPullback
public import CapSetLowerBound.PreAcceptSoundAndEta

@[expose] public section

namespace C4aCapSet

section
/-! ## Sign-Flipped Grouped Nodes, Adjoint-Eigenvector Family & Type-1 Step -/

/-- Coordinatewise sign flip `σ : Fin b → Bool` acting linearly on `Fin b → ZMod 3`. -/
def flipWord {b : ℕ} (σ : Fin b → Bool) (w : Fin b → ZMod 3) : Fin b → ZMod 3 :=
  fun r => if σ r then w r else -w r

/-- Configuration of one grouped node: a binary flag `V : BinGL b` and per-wire sign flips `σ`. -/
abbrev NodeCfg (b : ℕ) := BinGL b × (Fin b → Bool)

/-- Sign-flipped grouped-node partial coloring `nodeColor b V (flipWord σ w)`. -/
noncomputable def flipNodeColor (b : ℕ) (g : NodeCfg b) (w : Fin b → ZMod 3) : Option (ZMod 3) :=
  nodeColor b g.1 (flipWord g.2 w)

/-- Output weight functional: `α0` for color `0`, `α1` for nonzero colors `1, 2`. -/
def outWt (α0 α1 : ℝ) (c : ZMod 3) : ℝ :=
  if c = 0 then α0 else α1

/-- Output weight of an `Option (ZMod 3)` node result (`0` on `none`). -/
def optOutWt (α0 α1 : ℝ) (o : Option (ZMod 3)) : ℝ :=
  match o with
  | none => 0
  | some c => outWt α0 α1 c

lemma outWt_nonneg {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (c : ZMod 3) : 0 ≤ outWt α0 α1 c := by
  unfold outWt; split_ifs <;> assumption

lemma optOutWt_nonneg {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (o : Option (ZMod 3)) :
    0 ≤ optOutWt α0 α1 o := by
  cases o with
  | none => exact le_refl 0
  | some c => exact outWt_nonneg h0 h1 c

lemma flipWord_add {b : ℕ} (σ : Fin b → Bool) (u v : Fin b → ZMod 3) :
    flipWord σ (u + v) = flipWord σ u + flipWord σ v := by
  funext r; simp only [flipWord, Pi.add_apply]; cases σ r <;> [simp [add_comm]; simp]

lemma flipWord_zero {b : ℕ} (σ : Fin b → Bool) : flipWord σ 0 = 0 := by
  funext r; simp [flipWord]

lemma flipWord_inj {b : ℕ} (σ : Fin b → Bool) : Function.Injective (flipWord σ) := by
  intro u v h; funext r
  have hr := congrFun h r; simp only [flipWord] at hr
  cases hσ : σ r <;> simp [hσ] at hr <;> exact hr

lemma zeroSet_flipWord {b : ℕ} (σ : Fin b → Bool) (w : Fin b → ZMod 3) :
    zeroSet (flipWord σ w) = zeroSet w := by
  ext r; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]; unfold flipWord
  cases σ r <;> simp

lemma flipNodeColor_recovery {b : ℕ} (hb : 7 ≤ b) (g : NodeCfg b)
    {w1 w2 w3 : Fin b → ZMod 3} {c1 c2 c3 : ZMod 3}
    (h1 : flipNodeColor b g w1 = some c1)
    (h2 : flipNodeColor b g w2 = some c2)
    (h3 : flipNodeColor b g w3 = some c3)
    (hsum : w1 + w2 + w3 = 0)
    (hpi12 : coordSum (flipWord g.2 w1) = coordSum (flipWord g.2 w2)) :
    c1 + c2 + c3 = 0 ∧ (c1 = c2 → c2 = c3 → w1 = w2 ∧ w2 = w3) := by
  have hsum' : flipWord g.2 w1 + flipWord g.2 w2 + flipWord g.2 w3 = 0 := by
    rw [← flipWord_add, ← flipWord_add, hsum, flipWord_zero]
  have ⟨hc, hrec⟩ := nodeColor_recovery hb g.1 h1 h2 h3 hsum' hpi12
  refine ⟨hc, fun h12 h23 => ?_⟩
  have ⟨hw12, hw23⟩ := hrec h12 h23
  exact ⟨flipWord_inj g.2 hw12, flipWord_inj g.2 hw23⟩

lemma card_nodeCfg_pos (b : ℕ) : 0 < Fintype.card (NodeCfg b) := by
  classical
  rw [Fintype.card_prod, card_binGL]
  refine Nat.mul_pos ?_ (by simp)
  unfold fullRankCount; refine Finset.prod_pos fun j _ => ?_
  have hlt : 2 ^ j.val < 2 ^ b := Nat.pow_lt_pow_right (by omega) j.isLt; omega

/-- **Pointwise all-nonzero lower bound for `flipNodeColor`**:
for EVERY all-nonzero word `w`, averaging over `NodeCfg b` gives output `0` weight `≥ bOpt1 * α0`. -/
lemma flipNodeColor_allNonzero_wt_ge {b : ℕ} (hb : 144 ≤ b)
    {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1)
    {w : Fin b → ZMod 3} (hw : ∀ r, w r ≠ 0) :
    bOpt1 * α0 * (Fintype.card (NodeCfg b) : ℝ) ≤
      ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g w) := by
  classical
  let toAll : (Fin b → Bool) → AllNonzero b := fun σ =>
    ⟨flipWord σ w, fun r => by simp only [flipWord]; cases σ r <;> simp [hw r]⟩
  have htoAll_bij : Function.Bijective toAll := by
    constructor
    · intro σ1 σ2 h; funext r
      have hr := congrFun (congrArg Subtype.val h) r; simp only [toAll, flipWord] at hr
      cases h1' : σ1 r <;> cases h2' : σ2 r <;> simp [h1', h2'] at hr ⊢
      · exact absurd hr (zmod3_neg_of_ne_zero (hw r))
      · exact absurd hr.symm (zmod3_neg_of_ne_zero (hw r))
    · intro ⟨u, hu⟩
      refine ⟨fun r => decide (u r = w r), Subtype.ext (funext fun r => ?_)⟩
      simp only [toAll, flipWord]
      by_cases heq : u r = w r
      · simp [heq]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases zmod3_cases (u r) with hu0 | hu1 | hu2 <;>
        rcases zmod3_cases (w r) with hw0 | hw1 | hw2 <;>
        first | exact absurd hu0 (hu r) | exact absurd hw0 (hw r) |
          (exfalso; apply heq; rw [hu1, hw1]) | (exfalso; apply heq; rw [hu2, hw2]) |
          (rw [hu1, hw2]; decide) | (rw [hu2, hw1]; decide)
  let eAll : NodeCfg b ≃ BinGL b × AllNonzero b :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.ofBijective toAll htoAll_bij)
  let Good := Finset.univ.filter fun g : NodeCfg b => flipNodeColor b g w = some 0
  have hGood_card : Good.card =
      Fintype.card {p : BinGL b × AllNonzero b // nodeColor b p.1 p.2.1 = some 0} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ => ⟨eAll g, (Finset.mem_filter.1 hg).2⟩
        invFun := fun ⟨p, hp⟩ => ⟨eAll.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          change nodeColor b (eAll (eAll.symm p)).1 (eAll (eAll.symm p)).2.1 = some 0
          rw [Equiv.apply_symm_apply]; exact hp⟩⟩
        left_inv := fun ⟨g, _⟩ => Subtype.ext (eAll.symm_apply_apply g)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (eAll.apply_symm_apply p) }
  have hprob := nodeColor_allNonzero_prob_ge hb
  have hcard_cfg : (Fintype.card (NodeCfg b) : ℝ) = (Fintype.card (BinGL b) : ℝ) * (2 : ℝ) ^ b := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hge_sub : ∑ g ∈ Good, α0 ≤ ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g w) := by
    calc ∑ g ∈ Good, α0
        = ∑ g ∈ Good, optOutWt α0 α1 (flipNodeColor b g w) :=
          Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2]; simp [optOutWt, outWt]
      _ ≤ ∑ g ∈ Finset.univ, optOutWt α0 α1 (flipNodeColor b g w) :=
          Finset.sum_le_univ_sum_of_nonneg fun g => optOutWt_nonneg h0 h1 _
  calc bOpt1 * α0 * (Fintype.card (NodeCfg b) : ℝ)
      = α0 * (bOpt1 * ((Fintype.card (BinGL b) : ℝ) * (2 : ℝ) ^ b)) := by rw [hcard_cfg]; ring
    _ ≤ α0 * (Good.card : ℝ) := by rw [hGood_card]; exact mul_le_mul_of_nonneg_left hprob h0
    _ = ∑ _g ∈ Good, α0 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := hge_sub

/-- **Pointwise one-zero lower bound for `flipNodeColor`**:
for EVERY one-zero word `w`, averaging over `NodeCfg b` gives nonzero output weight `≥ etaOpt1 * α1`. -/
lemma flipNodeColor_oneZero_wt_ge {b : ℕ} (hb : 144 ≤ b)
    {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1)
    {w : Fin b → ZMod 3} (hz1 : (zeroSet w).card = 1) :
    etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ) ≤
      ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g w) := by
  classical
  rw [Fintype.sum_prod_type_right]
  have hcard_cfg : (Fintype.card (NodeCfg b) : ℝ) = (2 : ℝ) ^ b * (Fintype.card (BinGL b) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  have hper_sigma : ∀ σ : Fin b → Bool,
      etaOpt1 * α1 * (Fintype.card (BinGL b) : ℝ) ≤
        ∑ V : BinGL b, optOutWt α0 α1 (nodeColor b V (flipWord σ w)) := by
    intro σ
    have hz1' : (zeroSet (flipWord σ w)).card = 1 := by rw [zeroSet_flipWord]; exact hz1
    have hprob := nodeColor_oneZero_prob_ge hb hz1'
    let GoodV := Finset.univ.filter fun V : BinGL b => (nodeColor b V (flipWord σ w)).isSome
    have hGoodV_card : GoodV.card = Fintype.card {V : BinGL b // (nodeColor b V (flipWord σ w)).isSome} :=
      (Fintype.card_subtype _).symm
    have hsum_eq : ∑ V ∈ GoodV, α1 = ∑ V ∈ GoodV, optOutWt α0 α1 (nodeColor b V (flipWord σ w)) := by
      refine Finset.sum_congr rfl fun V hV => ?_
      rcases Option.isSome_iff_exists.1 (Finset.mem_filter.1 hV).2 with ⟨c, hc⟩
      have hcnz : c ≠ 0 := by
        rcases nodeColor_some_cases hc with ⟨hze, _⟩ | ⟨_, hnz⟩
        · rw [hze] at hz1'; simp at hz1'
        · exact hnz
      rw [hc]; simp [optOutWt, outWt, hcnz]
    calc etaOpt1 * α1 * (Fintype.card (BinGL b) : ℝ)
        = α1 * (etaOpt1 * (Fintype.card (BinGL b) : ℝ)) := by ring
      _ ≤ α1 * (GoodV.card : ℝ) := by rw [hGoodV_card]; exact mul_le_mul_of_nonneg_left hprob h1
      _ = ∑ _V ∈ GoodV, α1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ V ∈ GoodV, optOutWt α0 α1 (nodeColor b V (flipWord σ w)) := hsum_eq
      _ ≤ ∑ V ∈ Finset.univ, optOutWt α0 α1 (nodeColor b V (flipWord σ w)) :=
          Finset.sum_le_univ_sum_of_nonneg fun V => optOutWt_nonneg h0 h1 _
  calc etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)
      = ((2 ^ b : ℕ) : ℝ) * (etaOpt1 * α1 * (Fintype.card (BinGL b) : ℝ)) := by rw [hcard_cfg]; push_cast; ring
    _ = ∑ _σ : Fin b → Bool, (etaOpt1 * α1 * (Fintype.card (BinGL b) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => hper_sigma σ

/-- Pigeonhole averaging on a nonempty finite probability space. -/
lemma exists_ge_of_avg_ge {Ω : Type*} [Fintype Ω] (hpos : 0 < Fintype.card Ω)
    {f : Ω → ℝ} {c : ℝ} (hsum : c * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, f ω) :
    ∃ ω : Ω, c ≤ f ω := by
  by_contra hall; push Not at hall
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.card_pos.1 (by simpa using hpos)
  have hlt : ∑ ω : Ω, f ω < ∑ _ω : Ω, c := Finset.sum_lt_sum_of_nonempty hne fun ω _ => hall ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hlt; linarith

/-- Parallel cap-set translate hit count: for any vector `π : ι → ZMod 3` and any cap set `C`,
exactly `C.card` translates `t : ι → ZMod 3` satisfy `π - t ∈ C`. -/
lemma card_translate_hit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset (ι → ZMod 3)) (π : ι → ZMod 3) :
    (Finset.univ.filter fun t : ι → ZMod 3 => π - t ∈ C).card = C.card := by
  refine Finset.card_bij (fun t _ => π - t) ?_ ?_ ?_
  · intro t ht; exact (Finset.mem_filter.1 ht).2
  · intro t1 _ t2 _ h; simpa using congrArg (π - ·) h
  · intro c hc; refine ⟨π - c, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hc⟩, by simp⟩

/-- Helper: product of finite sums equals sum of products over `Fintype.piFinset`. -/
lemma sum_piFinset_prod {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (S : α → Finset β) (f : α → β → ℝ) :
    ∑ u ∈ Fintype.piFinset S, ∏ i : α, f i (u i) = ∏ i : α, ∑ b ∈ S i, f i b := by
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun u _ i _ => u i) ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_pi]; intro i _; exact (Fintype.mem_piFinset.1 hu) i
  · intro u1 _ u2 _ h; funext i; exact congrFun (congrFun h i) (Finset.mem_univ i)
  · intro p hp; refine ⟨fun i => p i (Finset.mem_univ i), ?_, rfl⟩
    rw [Fintype.mem_piFinset]; intro i; exact (Finset.mem_pi.1 hp) i (Finset.mem_univ i)
  · intro u _; rw [Finset.prod_attach (f := fun i => f i (u i))]

/-- Shared total weight of all-nonzero words on `Fin n` under `wtWord`. -/
lemma sum_wtWord_allNonzero (n : ℕ) (x : Fin n → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n → ZMod 3 => ∀ r, u r ≠ 0), wtWord x u = 1 := by
  classical
  have hset : (Finset.univ.filter fun u : Fin n → ZMod 3 => ∀ r, u r ≠ 0) =
      Fintype.piFinset (fun _ : Fin n => Finset.univ.filter fun c : ZMod 3 => c ≠ 0) := by
    ext u; simp [Fintype.mem_piFinset]
  rw [hset]; unfold wtWord; rw [sum_piFinset_prod]
  exact Finset.prod_eq_one fun r _ => sum_wtSym_nonzero (x r)

/-- Shared weight decomposition of one-zero words on `Fin n` (`biUnion` over unique zero `r0`). -/
lemma sum_wtWord_oneZero_eq {n : ℕ} (x : Fin n → ℝ) :
    let OneZ (r0 : Fin n) : Finset (Fin n → ZMod 3) :=
      Finset.univ.filter fun u => u r0 = 0 ∧ ∀ r, r ≠ r0 → u r ≠ 0
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) OneZ ∧
    ∑ u ∈ (Finset.univ : Finset (Fin n)).biUnion OneZ, wtWord x u = ∑ r : Fin n, x r := by
  classical
  intro OneZ
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) OneZ := by
    intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro u hu1 hu2; exact (Finset.mem_filter.1 hu2).2.2 r1 hne (Finset.mem_filter.1 hu1).2.1
  refine ⟨hdisj, ?_⟩
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  let S (r : Fin n) : Finset (ZMod 3) :=
    if r = r0 then {0} else Finset.univ.filter fun c : ZMod 3 => c ≠ 0
  have hset : OneZ r0 = Fintype.piFinset S := by
    ext u; simp only [OneZ, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h0', hne'⟩ r; by_cases hr : r = r0 <;> [subst hr; skip] <;> simp [S, *]
    · intro h; refine ⟨?_, fun r hr => ?_⟩
      · have h0' := h r0; simp [S] at h0'; exact h0'
      · have hr' := h r; simp [S, hr] at hr'; exact hr'
  rw [hset]; unfold wtWord; rw [sum_piFinset_prod, Finset.prod_eq_single r0]
  · simp [S, wtSym]
  · intro r _ hr; simp only [S, hr, ↓reduceIte]; exact sum_wtSym_nonzero (x r)
  · intro h; exact absurd (Finset.mem_univ r0) h

/-- A colorable family on input space `ι` with `n` output wires (`Fin n → ZMod 3`):
supports zero-sum preservation and exact input recovery whenever output colors agree. -/
structure ColorableFamily (ι : Type*) [Fintype ι] (n : ℕ) where
  A : Finset (ι → ZMod 3)
  f : (ι → ZMod 3) → (Fin n → ZMod 3)
  recovery : ∀ w1 ∈ A, ∀ w2 ∈ A, ∀ w3 ∈ A, w1 + w2 + w3 = 0 →
    f w1 + f w2 + f w3 = 0 ∧ (f w1 = f w2 → f w2 = f w3 → w1 = w2 ∧ w2 = w3)

/-- Adjoint-weighted total score of a `ColorableFamily` with input weights `x` and
output symbol weights `(α0, α1)`. -/
noncomputable def familyWt {ι : Type*} [Fintype ι] {n : ℕ} (F : ColorableFamily ι n)
    (x : ι → ℝ) (α0 α1 : ℝ) : ℝ :=
  ∑ w ∈ F.A, wtWord x w * ∏ j : Fin n, outWt α0 α1 (F.f w j)

/-- Restricting a `ColorableFamily` to all-nonzero outputs yields a valid `IsGenCapSet`
of total weight `familyWt F x 0 1`! -/
lemma ColorableFamily.toCapSet_nonzero {ι : Type*} [Fintype ι] {n : ℕ}
    (F : ColorableFamily ι n) (x : ι → ℝ) :
    let W := F.A.filter fun w => ∀ j : Fin n, F.f w j ≠ 0
    IsGenCapSet W ∧ wtSet x W = familyWt F x 0 1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro w1 hw1 w2 hw2 w3 hw3 hsum
    rw [Finset.mem_filter] at hw1 hw2 hw3
    have ⟨hfsum, hrec⟩ := F.recovery w1 hw1.1 w2 hw2.1 w3 hw3.1 hsum
    have hpt : ∀ j : Fin n, F.f w1 j = F.f w2 j ∧ F.f w2 j = F.f w3 j := fun j => by
      have hj := congrFun hfsum j
      have h1 := hw1.2 j; have h2 := hw2.2 j; have h3 := hw3.2 j
      simp only [Pi.add_apply, Pi.zero_apply] at hj
      rcases zmod3_cases (F.f w1 j) with e1 | e1 | e1 <;>
      rcases zmod3_cases (F.f w2 j) with e2 | e2 | e2 <;>
      rcases zmod3_cases (F.f w3 j) with e3 | e3 | e3 <;>
      first | exact absurd e1 h1 | exact absurd e2 h2 | exact absurd e3 h3 |
        (rw [e1, e2, e3]; exact ⟨rfl, rfl⟩) | (rw [e1, e2, e3] at hj; exact absurd hj (by decide))
    exact hrec (funext fun j => (hpt j).1) (funext fun j => (hpt j).2)
  · unfold wtSet familyWt
    rw [← Finset.sum_filter_add_sum_filter_not F.A (fun w => ∀ j : Fin n, F.f w j ≠ 0)]
    have hzero : ∑ w ∈ F.A.filter (fun w => ¬∀ j : Fin n, F.f w j ≠ 0),
        wtWord x w * ∏ j : Fin n, outWt 0 1 (F.f w j) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hnot := (Finset.mem_filter.1 hw).2; push Not at hnot; rcases hnot with ⟨j0, hj0⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [outWt, hj0]), mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hnz := (Finset.mem_filter.1 hw).2
    rw [Finset.prod_eq_one fun j _ => by simp [outWt, hnz j], mul_one]

/-- Trivial depth-0 `ColorableFamily` on `Empty` outputting all `1`'s. -/
def ColorableFamily.baseOnes (n : ℕ) : ColorableFamily Empty n where
  A := Finset.univ
  f _ := fun _ => 1
  recovery _ _ _ _ _ _ _ :=
    ⟨funext fun _ => zmod3_add_self_three 1,
     fun _ _ => ⟨funext fun e => Empty.elim e, funext fun e => Empty.elim e⟩⟩

lemma familyWt_baseOnes (n : ℕ) (x : Empty → ℝ) (α0 α1 : ℝ) :
    familyWt (ColorableFamily.baseOnes n) x α0 α1 = α1 ^ n := by
  dsimp only [familyWt, ColorableFamily.baseOnes, wtWord]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have huniv : (Finset.univ : Finset (Empty → ZMod 3)) = {Empty.elim} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext e; exact Empty.elim e
  rw [huniv, Finset.sum_singleton]; simp [outWt, h10]

/-- Shared helper: sum over `(g, tr, u)` of translation-indicator `π(g, u) - tr ∈ C` times a
product weight factors as `C.card * ∏ j, ∑ u_j, ∑ g_j, Fval j u_j g_j`. -/
lemma node_coordSum_tr_factor {n : ℕ} {G U : Type*} [Fintype G] [Fintype U]
    (C : Finset (Fin n → ZMod 3)) (π : Fin n → G → U → ZMod 3)
    (Fval : Fin n → U → G → ℝ) :
    ∑ g : Fin n → G, ∑ tr : Fin n → ZMod 3, ∑ u : Fin n → U,
      (if (fun j : Fin n => π j (g j) (u j)) - tr ∈ C then (1 : ℝ) else 0) *
      ∏ j : Fin n, Fval j (u j) (g j) =
    (C.card : ℝ) * ∏ j : Fin n, ∑ u_j : U, ∑ g_j : G, Fval j u_j g_j := by
  classical
  have htr_eval : ∀ g : Fin n → G,
      ∑ tr : Fin n → ZMod 3, ∑ u : Fin n → U,
        (if (fun j => π j (g j) (u j)) - tr ∈ C then (1 : ℝ) else 0) *
        ∏ j : Fin n, Fval j (u j) (g j) =
      (C.card : ℝ) * ∑ u : Fin n → U, ∏ j : Fin n, Fval j (u j) (g j) := fun g => by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_translate_hit]
  simp_rw [htr_eval, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  have h1 : ∀ u : Fin n → U, ∑ g : Fin n → G, ∏ j : Fin n, Fval j (u j) (g j) =
      ∏ j : Fin n, ∑ g_j : G, Fval j (u j) g_j := fun u => (Fintype.prod_sum (fun j g_j => Fval j (u j) g_j)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u_j => ∑ g_j : G, Fval j u_j g_j)]

/-- Sum of `wtWord x u * optOutWt α0 α1 (flipNodeColor b g (snoc u y))` over fresh inputs
`u : Fin (b - 1) → ZMod 3` and `g : NodeCfg b`, yielding the exact `K_b(t)^T` adjoint step! -/
lemma single_node_fresh_adjoint {b : ℕ} (hb : 144 ≤ b)
    (x_fresh : Fin (b - 1) → ℝ) (hx : ∀ r, 0 ≤ x_fresh r)
    {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1) (y : ZMod 3) :
    let t := ∑ r : Fin (b - 1), x_fresh r
    let snoc : (Fin (b - 1) → ZMod 3) → (Fin b → ZMod 3) := fun u r =>
      if hr : r.val < b - 1 then u ⟨r.val, hr⟩ else y
    (outWt (etaOpt1 * α1) (etaOpt1 * t * α1 + bOpt1 * α0) y) * (Fintype.card (NodeCfg b) : ℝ) ≤
      ∑ u : Fin (b - 1) → ZMod 3, wtWord x_fresh u *
        ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) := by
  classical
  intro t snoc
  let AllNZ : Finset (Fin (b - 1) → ZMod 3) := Finset.univ.filter fun u => ∀ r, u r ≠ 0
  have hAllNZ_wt := sum_wtWord_allNonzero (b - 1) x_fresh
  by_cases hy0 : y = 0
  · have hterm : ∀ u ∈ AllNZ,
        wtWord x_fresh u * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) ≤
          wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) := by
      intro u hu
      have hunz : ∀ r, u r ≠ 0 := (Finset.mem_filter.1 hu).2
      have hz1 : (zeroSet (snoc u)).card = 1 := by
        have hzs : zeroSet (snoc u) = {⟨b - 1, by omega⟩} := by
          ext r; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, snoc]
          by_cases hr : r.val < b - 1
          · simp only [hr, ↓reduceDIte]; constructor
            · intro h; exact absurd h (hunz ⟨r.val, hr⟩)
            · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · simp only [hr, ↓reduceDIte, hy0, true_iff]; exact Fin.ext (by dsimp; omega)
        rw [hzs, Finset.card_singleton]
      exact mul_le_mul_of_nonneg_left (flipNodeColor_oneZero_wt_ge hb h0 h1 hz1) (wtWord_nonneg hx u)
    have hsub : ∑ u ∈ AllNZ, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) ≤
        ∑ u : Fin (b - 1) → ZMod 3, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) :=
      Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (wtWord_nonneg hx u) (Finset.sum_nonneg fun g _ => optOutWt_nonneg h0 h1 _)
    simp only [outWt, hy0, ↓reduceIte]
    calc etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)
        = (∑ u ∈ AllNZ, wtWord x_fresh u) * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) := by rw [hAllNZ_wt, one_mul]
      _ = ∑ u ∈ AllNZ, wtWord x_fresh u * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) := Finset.sum_mul ..
      _ ≤ ∑ u ∈ AllNZ, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) := Finset.sum_le_sum hterm
      _ ≤ _ := hsub
  · let OneZ (r0 : Fin (b - 1)) : Finset (Fin (b - 1) → ZMod 3) :=
      Finset.univ.filter fun u => u r0 = 0 ∧ ∀ r, r ≠ r0 → u r ≠ 0
    let OneZAll : Finset (Fin (b - 1) → ZMod 3) := Finset.univ.biUnion OneZ
    have hOneZAll_wt : ∑ u ∈ OneZAll, wtWord x_fresh u = t := (sum_wtWord_oneZero_eq x_fresh).2
    have hdisj_all : Disjoint AllNZ OneZAll := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases Finset.mem_biUnion.1 hu2 with ⟨r0, _, hr0⟩
      exact (Finset.mem_filter.1 hu1).2 r0 (Finset.mem_filter.1 hr0).2.1
    have hterm_nz : ∀ u ∈ AllNZ,
        wtWord x_fresh u * (bOpt1 * α0 * (Fintype.card (NodeCfg b) : ℝ)) ≤
          wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) := fun u hu => by
      have hunz : ∀ r, snoc u r ≠ 0 := fun r => by
        dsimp only [snoc]; split_ifs with hr <;> [exact (Finset.mem_filter.1 hu).2 ⟨r.val, hr⟩; exact hy0]
      exact mul_le_mul_of_nonneg_left (flipNodeColor_allNonzero_wt_ge hb h0 h1 hunz) (wtWord_nonneg hx u)
    have hterm_oz : ∀ u ∈ OneZAll,
        wtWord x_fresh u * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) ≤
          wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) := fun u hu => by
      rcases Finset.mem_biUnion.1 hu with ⟨r0, _, hr0⟩
      have ⟨hu0, hune⟩ := (Finset.mem_filter.1 hr0).2
      have hz1 : (zeroSet (snoc u)).card = 1 := by
        have hzs : zeroSet (snoc u) = {⟨r0.val, by omega⟩} := by
          ext r; simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, snoc]
          by_cases hr : r.val < b - 1
          · simp only [hr, ↓reduceDIte]; constructor
            · intro h; by_contra hne
              exact hune _ (fun heq => hne (Fin.ext (show r.val = r0.val from congrArg Fin.val heq))) h
            · intro h
              have hval : r.val = r0.val := congrArg Fin.val h
              rw [show (⟨r.val, hr⟩ : Fin (b - 1)) = r0 from Fin.ext hval]
              exact hu0
          · simp only [hr, ↓reduceDIte]; constructor
            · intro h; exact absurd h hy0
            · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [hzs, Finset.card_singleton]
      exact mul_le_mul_of_nonneg_left (flipNodeColor_oneZero_wt_ge hb h0 h1 hz1) (wtWord_nonneg hx u)
    have hsub : ∑ u ∈ AllNZ ∪ OneZAll, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) ≤
        ∑ u : Fin (b - 1) → ZMod 3, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) :=
      Finset.sum_le_univ_sum_of_nonneg fun u => mul_nonneg (wtWord_nonneg hx u) (Finset.sum_nonneg fun g _ => optOutWt_nonneg h0 h1 _)
    simp only [outWt, hy0, ↓reduceIte]
    calc (etaOpt1 * t * α1 + bOpt1 * α0) * (Fintype.card (NodeCfg b) : ℝ)
        = (∑ u ∈ AllNZ, wtWord x_fresh u) * (bOpt1 * α0 * (Fintype.card (NodeCfg b) : ℝ)) +
          (∑ u ∈ OneZAll, wtWord x_fresh u) * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) := by rw [hAllNZ_wt, hOneZAll_wt]; ring
      _ = ∑ u ∈ AllNZ, wtWord x_fresh u * (bOpt1 * α0 * (Fintype.card (NodeCfg b) : ℝ)) +
          ∑ u ∈ OneZAll, wtWord x_fresh u * (etaOpt1 * α1 * (Fintype.card (NodeCfg b) : ℝ)) := by rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ u ∈ AllNZ, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) +
          ∑ u ∈ OneZAll, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) :=
            add_le_add (Finset.sum_le_sum hterm_nz) (Finset.sum_le_sum hterm_oz)
      _ = ∑ u ∈ AllNZ ∪ OneZAll, wtWord x_fresh u * ∑ g : NodeCfg b, optOutWt α0 α1 (flipNodeColor b g (snoc u)) :=
            (Finset.sum_union hdisj_all).symm
      _ ≤ _ := hsub

/-- **One-layer Type-1 greedy averaging step**:
given `F : ColorableFamily ι n`, `b ≥ 144`, fresh weights `x_fresh : Fin (b - 1) → ℝ` with sum `t`,
and `z, Lz` satisfying `z^n / Lz ≤ maxCapSet n`, produces a next-layer family
`F' : ColorableFamily (ι ⊕ (Fin n × Fin (b - 1))) n` with
`familyWt F' ≥ (1 / Lz) * familyWt F x (β * η * α1) (β * η * t * α1 + β * B * α0)`! -/
theorem type1_chain_step {ι : Type*} [Fintype ι] {n b : ℕ} (hb : 144 ≤ b)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (x_fresh : Fin (b - 1) → ℝ) (hxf : ∀ r, 0 ≤ x_fresh r)
    {z Lz : ℝ} (_hz : 0 < z) (_hLz : 0 < Lz) (hcap : z ^ n / Lz ≤ (maxCapSet n : ℝ))
    {α0 α1 : ℝ} (h0 : 0 ≤ α0) (h1 : 0 ≤ α1)
    (F : ColorableFamily ι n) :
    let β := z / 3
    let t := ∑ r : Fin (b - 1), x_fresh r
    ∃ F' : ColorableFamily (ι ⊕ (Fin n × Fin (b - 1))) n,
      (1 / Lz) * familyWt F x (β * etaOpt1 * α1) (β * etaOpt1 * t * α1 + β * bOpt1 * α0) ≤
        familyWt F' (Sum.elim x (fun p => x_fresh p.2)) α0 α1 := by
  classical
  intro β t
  rcases exists_maxGenCapSet (Fin n) with ⟨Cn, hCn_cap, hCn_card⟩; rw [Fintype.card_fin] at hCn_card
  let snoc (y : ZMod 3) (u : Fin (b - 1) → ZMod 3) : Fin b → ZMod 3 :=
    fun r => if hr : r.val < b - 1 then u ⟨r.val, hr⟩ else y
  let Ω := (Fin n → NodeCfg b) × (Fin n → ZMod 3)
  let mkFam (ω : Ω) : ColorableFamily (ι ⊕ (Fin n × Fin (b - 1))) n :=
    let g := ω.1; let tr := ω.2
    let wordIn (v : ι ⊕ (Fin n × Fin (b - 1)) → ZMod 3) (j : Fin n) : Fin b → ZMod 3 :=
      snoc (F.f (v ∘ Sum.inl) j) (fun r => v (Sum.inr (j, r)))
    { A := Finset.univ.filter fun v =>
        v ∘ Sum.inl ∈ F.A ∧
        (fun j : Fin n => coordSum (flipWord (g j).2 (wordIn v j))) - tr ∈ Cn ∧
        ∀ j : Fin n, (flipNodeColor b (g j) (wordIn v j)).isSome
      f := fun v j => (flipNodeColor b (g j) (wordIn v j)).getD 0
      recovery := fun v1 hv1 v2 hv2 v3 hv3 hsum => by
        rw [Finset.mem_filter] at hv1 hv2 hv3
        rcases hv1.2 with ⟨hA1, htr1, hacc1⟩; rcases hv2.2 with ⟨hA2, htr2, hacc2⟩; rcases hv3.2 with ⟨hA3, htr3, hacc3⟩
        have hsumL : v1 ∘ Sum.inl + v2 ∘ Sum.inl + v3 ∘ Sum.inl = 0 := funext fun i => by
          simpa [Function.comp_apply, Pi.add_apply] using congrFun hsum (Sum.inl i)
        have ⟨hfsum, hfrec⟩ := F.recovery _ hA1 _ hA2 _ hA3 hsumL
        have hwin_sum : ∀ j : Fin n, wordIn v1 j + wordIn v2 j + wordIn v3 j = 0 := fun j => funext fun r => by
          simp only [wordIn, snoc, Pi.add_apply]; split_ifs with hr
          · simpa [Pi.add_apply] using congrFun hsum (Sum.inr (j, ⟨r.val, hr⟩))
          · simpa [Pi.add_apply] using congrFun hfsum j
        have hpi_sum :
            ((fun j => coordSum (flipWord (g j).2 (wordIn v1 j))) - tr) +
            ((fun j => coordSum (flipWord (g j).2 (wordIn v2 j))) - tr) +
            ((fun j => coordSum (flipWord (g j).2 (wordIn v3 j))) - tr) = 0 := funext fun j => by
          have hj_flip : flipWord (g j).2 (wordIn v1 j) + flipWord (g j).2 (wordIn v2 j) +
              flipWord (g j).2 (wordIn v3 j) = 0 := by rw [← flipWord_add, ← flipWord_add, hwin_sum j, flipWord_zero]
          have hcs : coordSum (flipWord (g j).2 (wordIn v1 j)) +
              coordSum (flipWord (g j).2 (wordIn v2 j)) + coordSum (flipWord (g j).2 (wordIn v3 j)) = 0 := by
            unfold coordSum; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_eq_zero fun r _ => by simpa [Pi.add_apply] using congrFun hj_flip r
          have h3tr := zmod3_add_self_three (tr j)
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; linear_combination hcs - h3tr
        have ⟨hp12, _⟩ := hCn_cap _ htr1 _ htr2 _ htr3 hpi_sum
        have hpi12 : ∀ j : Fin n, coordSum (flipWord (g j).2 (wordIn v1 j)) = coordSum (flipWord (g j).2 (wordIn v2 j)) := fun j => by
          have hj := congrFun hp12 j
          simp only [Pi.sub_apply] at hj
          exact sub_left_inj.1 hj
        have hnode : ∀ j : Fin n,
            (flipNodeColor b (g j) (wordIn v1 j)).getD 0 + (flipNodeColor b (g j) (wordIn v2 j)).getD 0 +
            (flipNodeColor b (g j) (wordIn v3 j)).getD 0 = 0 ∧
            ((flipNodeColor b (g j) (wordIn v1 j)).getD 0 = (flipNodeColor b (g j) (wordIn v2 j)).getD 0 →
             (flipNodeColor b (g j) (wordIn v2 j)).getD 0 = (flipNodeColor b (g j) (wordIn v3 j)).getD 0 →
             wordIn v1 j = wordIn v2 j ∧ wordIn v2 j = wordIn v3 j) := fun j => by
          rcases Option.isSome_iff_exists.1 (hacc1 j) with ⟨c1, hc1⟩
          rcases Option.isSome_iff_exists.1 (hacc2 j) with ⟨c2, hc2⟩
          rcases Option.isSome_iff_exists.1 (hacc3 j) with ⟨c3, hc3⟩
          rw [hc1, hc2, hc3]; simp only [Option.getD_some]
          exact flipNodeColor_recovery (by omega) (g j) hc1 hc2 hc3 (hwin_sum j) (hpi12 j)
        refine ⟨funext fun j => (hnode j).1, fun h12 h23 => ?_⟩
        have hwin_eq : ∀ j : Fin n, wordIn v1 j = wordIn v2 j ∧ wordIn v2 j = wordIn v3 j :=
          fun j => (hnode j).2 (congrFun h12 j) (congrFun h23 j)
        have hf12 : F.f (v1 ∘ Sum.inl) = F.f (v2 ∘ Sum.inl) := funext fun j => by
          have := congrFun (hwin_eq j).1 ⟨b - 1, by omega⟩; simp [wordIn, snoc] at this; exact this
        have hf23 : F.f (v2 ∘ Sum.inl) = F.f (v3 ∘ Sum.inl) := funext fun j => by
          have := congrFun (hwin_eq j).2 ⟨b - 1, by omega⟩; simp [wordIn, snoc] at this; exact this
        have ⟨hL12, hL23⟩ := hfrec hf12 hf23
        refine ⟨funext fun s => ?_, funext fun s => ?_⟩
        · cases s with | inl i => exact congrFun hL12 i | inr p =>
            have := congrFun (hwin_eq p.1).1 ⟨p.2.val, by omega⟩; simp [wordIn, snoc, p.2.isLt] at this; exact this
        · cases s with | inl i => exact congrFun hL23 i | inr p =>
            have := congrFun (hwin_eq p.1).2 ⟨p.2.val, by omega⟩; simp [wordIn, snoc, p.2.isLt] at this; exact this }
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.mul_pos (pow_pos (card_nodeCfg_pos b) n) (by positivity)
  let xAll := Sum.elim x (fun p : Fin n × Fin (b - 1) => x_fresh p.2)
  suffices havg :
      ((1 / Lz) * familyWt F x (β * etaOpt1 * α1) (β * etaOpt1 * t * α1 + β * bOpt1 * α0)) *
        (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, familyWt (mkFam ω) xAll α0 α1 by
    rcases exists_ge_of_avg_ge hΩ_pos havg with ⟨ω, hω⟩; exact ⟨mkFam ω, hω⟩
  let eSplit : (ι ⊕ (Fin n × Fin (b - 1)) → ZMod 3) ≃ (ι → ZMod 3) × (Fin n → Fin (b - 1) → ZMod 3) :=
    { toFun := fun v => (v ∘ Sum.inl, fun j r => v (Sum.inr (j, r)))
      invFun := fun p => Sum.elim p.1 (fun q => p.2 q.1 q.2)
      left_inv := fun v => funext fun s => by cases s <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hwt_split : ∀ (w : ι → ZMod 3) (u : Fin n → Fin (b - 1) → ZMod 3),
      wtWord xAll (eSplit.symm (w, u)) = wtWord x w * ∏ j : Fin n, wtWord x_fresh (u j) := fun w u => by
    unfold wtWord xAll eSplit; rw [Fintype.prod_sum_type, Fintype.prod_prod_type]; rfl
  have hfam_eq : ∀ ω : Ω, familyWt (mkFam ω) xAll α0 α1 =
      ∑ w ∈ F.A, wtWord x w * ∑ u : Fin n → Fin (b - 1) → ZMod 3,
        (if (fun j : Fin n => coordSum (flipWord (ω.1 j).2 (snoc (F.f w j) (u j)))) - ω.2 ∈ Cn then (1 : ℝ) else 0) *
        ∏ j : Fin n, (wtWord x_fresh (u j) * optOutWt α0 α1 (flipNodeColor b (ω.1 j) (snoc (F.f w j) (u j)))) := by
    intro ⟨g, tr⟩; unfold familyWt
    rw [Finset.sum_filter, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ F.A)]
    swap
    · intro w _ hnot; refine Finset.sum_eq_zero fun u _ => ?_
      have hcompL : eSplit.symm (w, u) ∘ Sum.inl = w := rfl; dsimp only [mkFam]; simp [hcompL, hnot]
    refine Finset.sum_congr rfl fun w hw => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [mkFam]; simp only [show eSplit.symm (w, u) ∘ Sum.inl = w from rfl,
      show ∀ j, (fun r => eSplit.symm (w, u) (Sum.inr (j, r))) = u j from fun _ => rfl, hw, true_and]
    by_cases htr : (fun j => coordSum (flipWord (g j).2 (snoc (F.f w j) (u j)))) - tr ∈ Cn
    · simp only [htr, true_and, ↓reduceIte, one_mul]
      by_cases hall : ∀ j : Fin n, (flipNodeColor b (g j) (snoc (F.f w j) (u j))).isSome
      · simp only [hall, hwt_split, implies_true, ↓reduceIte]
        have hprod_eq : (∏ j : Fin n, outWt α0 α1 ((flipNodeColor b (g j) (snoc (F.f w j) (u j))).getD 0)) =
            ∏ j : Fin n, optOutWt α0 α1 (flipNodeColor b (g j) (snoc (F.f w j) (u j))) :=
          Finset.prod_congr rfl fun j _ => by rcases Option.isSome_iff_exists.1 (hall j) with ⟨c, hc⟩; simp [hc, optOutWt]
        rw [hprod_eq, mul_assoc, Finset.prod_mul_distrib]
      · simp only [hall, ↓reduceIte]; push Not at hall; rcases hall with ⟨j0, hj0⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [Option.not_isSome_iff_eq_none.1 hj0, optOutWt]), mul_zero]
    · simp only [htr, false_and, ↓reduceIte, zero_mul, mul_zero]
  simp_rw [hfam_eq]; rw [Finset.sum_comm]
  unfold familyWt; rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  let Fval (j : Fin n) (u_j : Fin (b - 1) → ZMod 3) (g_j : NodeCfg b) : ℝ :=
    wtWord x_fresh u_j * optOutWt α0 α1 (flipNodeColor b g_j (snoc (F.f w j) u_j))
  have hfac := node_coordSum_tr_factor Cn (fun j (g_j : NodeCfg b) u_j => coordSum (flipWord g_j.2 (snoc (F.f w j) u_j))) Fval
  change _ ≤ wtWord x w * ∑ g : Fin n → NodeCfg b, ∑ tr : Fin n → ZMod 3, ∑ u : Fin n → Fin (b - 1) → ZMod 3,
    (if (fun j => coordSum (flipWord (g j).2 (snoc (F.f w j) (u j)))) - tr ∈ Cn then (1 : ℝ) else 0) * ∏ j : Fin n, Fval j (u j) (g j)
  rw [hfac]
  have hprod_ge :
      (∏ j : Fin n, outWt (etaOpt1 * α1) (etaOpt1 * t * α1 + bOpt1 * α0) (F.f w j)) * ((Fintype.card (NodeCfg b) : ℝ) ^ n) ≤
      ∏ j : Fin n, ∑ u_j : Fin (b - 1) → ZMod 3, ∑ g_j : NodeCfg b, Fval j u_j g_j := by
    have hpow : (Fintype.card (NodeCfg b) : ℝ) ^ n = ∏ _j : Fin n, (Fintype.card (NodeCfg b) : ℝ) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine prod_le_prod_real Finset.univ (fun j _ => mul_nonneg (outWt_nonneg (mul_nonneg (by unfold etaOpt1; positivity) h1)
      (add_nonneg (mul_nonneg (mul_nonneg (by unfold etaOpt1; positivity) (Finset.sum_nonneg fun r _ => hxf r)) h1)
        (mul_nonneg (by unfold bOpt1; positivity) h0)) _) (Nat.cast_nonneg _)) fun j _ => by
      simp_rw [Fval, ← Finset.mul_sum]; exact single_node_fresh_adjoint hb x_fresh hxf h0 h1 (F.f w j)
  have hbeta_pull :
      ∏ j : Fin n, outWt (β * etaOpt1 * α1) (β * etaOpt1 * t * α1 + β * bOpt1 * α0) (F.f w j) =
      β ^ n * ∏ j : Fin n, outWt (etaOpt1 * α1) (etaOpt1 * t * α1 + bOpt1 * α0) (F.f w j) := by
    have hpow : β ^ n = ∏ _j : Fin n, β := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by unfold outWt; split_ifs <;> ring
  have hcard_Ω : (Fintype.card Ω : ℝ) = (Fintype.card (NodeCfg b) : ℝ) ^ n * (3 : ℝ) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card]; push_cast; rfl
  have hCn_ge : (1 / Lz) * β ^ n * (3 : ℝ) ^ n ≤ (Cn.card : ℝ) := by
    rw [hCn_card, mul_assoc, show β ^ n * (3 : ℝ) ^ n = z ^ n by rw [← mul_pow]; dsimp only [β]; ring, one_div, inv_mul_eq_div]
    exact hcap
  have hprod_nn : 0 ≤ ∏ j : Fin n, outWt (etaOpt1 * α1) (etaOpt1 * t * α1 + bOpt1 * α0) (F.f w j) :=
    Finset.prod_nonneg fun j _ => outWt_nonneg (mul_nonneg (by unfold etaOpt1; positivity) h1)
      (add_nonneg (mul_nonneg (mul_nonneg (by unfold etaOpt1; positivity) (Finset.sum_nonneg fun r _ => hxf r)) h1)
        (mul_nonneg (by unfold bOpt1; positivity) h0)) _
  have hstep1 := mul_le_mul hCn_ge hprod_ge (mul_nonneg hprod_nn (pow_nonneg (Nat.cast_nonneg _) n)) (Nat.cast_nonneg _)
  calc ((1 / Lz) * (wtWord x w * ∏ j : Fin n,
          outWt (β * etaOpt1 * α1) (β * etaOpt1 * t * α1 + β * bOpt1 * α0) (F.f w j))) * (Fintype.card Ω : ℝ)
      = wtWord x w * (((1 / Lz) * β ^ n * (3 : ℝ) ^ n) *
          ((∏ j : Fin n, outWt (etaOpt1 * α1) (etaOpt1 * t * α1 + bOpt1 * α0) (F.f w j)) *
            (Fintype.card (NodeCfg b) : ℝ) ^ n)) := by rw [hbeta_pull, hcard_Ω]; ring
    _ ≤ wtWord x w * ((Cn.card : ℝ) * ∏ j : Fin n, ∑ u_j : Fin (b - 1) → ZMod 3, ∑ g_j : NodeCfg b, Fval j u_j g_j) :=
        mul_le_mul_of_nonneg_left hstep1 (wtWord_nonneg hx w)

end

end C4aCapSet
