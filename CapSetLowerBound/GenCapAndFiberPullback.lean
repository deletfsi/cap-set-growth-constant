module

public import CapSetLowerBound.AlphabetSpecs

@[expose] public section

namespace C4aCapSet

section
/-! ## Generalized Cap Sets, Deterministic Fiber Pullbacks, and Dimension Helpers -/

/-- A finite subset `W ⊆ (ι → ZMod 3)` is a cap set if no three not-all-equal elements sum to `0`. -/
def IsGenCapSet {ι : Type*} (W : Finset (ι → ZMod 3)) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, a + b + c = 0 → a = b ∧ b = c

/-- A finite subset `C ⊆ (ι → Vec7)` is a cap set in `(𝔽₃⁷)^ι`. -/
def IsVec7Cap {ι : Type*} (C : Finset (ι → Vec7)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a + b + c = 0 → a = b ∧ b = c

/-- Normalized symbol weight: `x` on `0`, `1/2` on each nonzero symbol `1, 2`. -/
noncomputable def wtSym (x : ℝ) (c : ZMod 3) : ℝ :=
  if c = 0 then x else (1 / 2 : ℝ)

/-- Normalized product weight of a word `w : ι → ZMod 3`. -/
noncomputable def wtWord {ι : Type*} [Fintype ι] (x : ι → ℝ) (w : ι → ZMod 3) : ℝ :=
  ∏ i : ι, wtSym (x i) (w i)

/-- Total normalized weight of a finite set of words `W`. -/
noncomputable def wtSet {ι : Type*} [Fintype ι] (x : ι → ℝ) (W : Finset (ι → ZMod 3)) : ℝ :=
  ∑ w ∈ W, wtWord x w

lemma wtSym_nonneg {x : ℝ} (hx : 0 ≤ x) (c : ZMod 3) : 0 ≤ wtSym x c := by
  unfold wtSym; split_ifs <;> linarith

lemma wtWord_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (w : ι → ZMod 3) :
    0 ≤ wtWord x w :=
  Finset.prod_nonneg fun i _ => wtSym_nonneg (hx i) (w i)

lemma wtSet_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (W : Finset (ι → ZMod 3)) : 0 ≤ wtSet x W :=
  Finset.sum_nonneg fun w _ => wtWord_nonneg hx w

/-- Sum of `wtSym x c` over nonzero `c ∈ {1, 2}` equals `1`. -/
lemma sum_wtSym_nonzero (x : ℝ) :
    ∑ c ∈ (Finset.univ.filter fun c : ZMod 3 => c ≠ 0), wtSym x c = 1 := by
  have hset : (Finset.univ.filter fun c : ZMod 3 => c ≠ 0) = ({1, 2} : Finset (ZMod 3)) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rcases zmod3_cases c with rfl | rfl | rfl <;> decide
  rw [hset, Finset.sum_pair (by decide)]
  simp only [wtSym]
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  simp only [h1, h2, ↓reduceIte]; norm_num

/-- Reindexing a `IsGenCapSet` along an equivalence `e : ι' ≃ ι` preserves cap-set and weight. -/
lemma isGenCapSet_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) {x : ι → ℝ} {W : Finset (ι → ZMod 3)} (hW : IsGenCapSet W) :
    let W' := W.image (fun w => w ∘ e)
    IsGenCapSet W' ∧ wtSet (x ∘ e) W' = wtSet x W := by
  classical
  have hinj : Function.Injective (fun w : ι → ZMod 3 => w ∘ e) := by
    intro w1 w2 h; funext i; simpa using congrFun h (e.symm i)
  refine ⟨?_, ?_⟩
  · intro a ha b hb c hc hsum
    rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.1 hc with ⟨w, hw, rfl⟩
    have hsum' : u + v + w = 0 := by
      funext i; have hi := congrFun hsum (e.symm i)
      simpa [Function.comp_apply, Pi.add_apply] using hi
    have ⟨huv, hvw⟩ := hW u hu v hv w hw hsum'
    subst huv; subst hvw; exact ⟨rfl, rfl⟩
  · unfold wtSet
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold wtWord
    exact Fintype.prod_equiv e (fun i' => wtSym (x (e i')) (w (e i')))
      (fun i => wtSym (x i) (w i)) (fun _ => rfl)

/-- Cartesian product of two `IsGenCapSet`s on `ι1` and `ι2` yields a cap set on `ι1 ⊕ ι2`
with exact product of weights. -/
lemma isGenCapSet_sum_prod {ι1 ι2 : Type*} [Fintype ι1] [Fintype ι2]
    {x1 : ι1 → ℝ} {x2 : ι2 → ℝ}
    {W1 : Finset (ι1 → ZMod 3)} {W2 : Finset (ι2 → ZMod 3)}
    (h1 : IsGenCapSet W1) (h2 : IsGenCapSet W2) :
    ∃ W : Finset (ι1 ⊕ ι2 → ZMod 3),
      IsGenCapSet W ∧ wtSet (Sum.elim x1 x2) W = wtSet x1 W1 * wtSet x2 W2 := by
  classical
  let mk : (ι1 → ZMod 3) × (ι2 → ZMod 3) → (ι1 ⊕ ι2 → ZMod 3) :=
    fun p => Sum.elim p.1 p.2
  have hinj : Function.Injective mk := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simpa [mk] using congrFun h (Sum.inl i)
    · simpa [mk] using congrFun h (Sum.inr j)
  refine ⟨(W1 ×ˢ W2).image mk, ?_, ?_⟩
  · intro a ha b hb c hc hsum
    rcases Finset.mem_image.1 ha with ⟨⟨u1, v1⟩, hp1, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨⟨u2, v2⟩, hp2, rfl⟩
    rcases Finset.mem_image.1 hc with ⟨⟨u3, v3⟩, hp3, rfl⟩
    rw [Finset.mem_product] at hp1 hp2 hp3
    have hu : u1 + u2 + u3 = 0 := by funext i; simpa [mk, Pi.add_apply] using congrFun hsum (Sum.inl i)
    have hv : v1 + v2 + v3 = 0 := by funext j; simpa [mk, Pi.add_apply] using congrFun hsum (Sum.inr j)
    have ⟨hu12, hu23⟩ := h1 u1 hp1.1 u2 hp2.1 u3 hp3.1 hu
    have ⟨hv12, hv23⟩ := h2 v1 hp1.2 v2 hp2.2 v3 hp3.2 hv
    subst hu12; subst hu23; subst hv12; subst hv23
    exact ⟨rfl, rfl⟩
  · unfold wtSet
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold wtWord; rw [Fintype.prod_sum_type]; rfl

/-- Singleton all-`1` word on `ι` is a cap set of weight `(1/2) ^ |ι|`. -/
lemma isGenCapSet_singleton_ones (ι : Type*) [Fintype ι] (x : ι → ℝ) :
    let W : Finset (ι → ZMod 3) := {fun _ => 1}
    IsGenCapSet W ∧ wtSet x W = (1 / 2 : ℝ) ^ Fintype.card ι := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb c hc _
    simp only [Finset.mem_singleton] at ha hb hc
    exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
  · unfold wtSet wtWord wtSym
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [h10]

/-- Maximum cap set in `ι → ZMod 3` (transported from `Fin (Fintype.card ι)` via `equivFin`). -/
lemma exists_maxGenCapSet (ι : Type*) [Fintype ι] :
    ∃ C : Finset (ι → ZMod 3), IsGenCapSet C ∧ C.card = maxCapSet (Fintype.card ι) := by
  classical
  rcases exists_maxCapSet (Fintype.card ι) with ⟨S, hS, hcard⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let C : Finset (ι → ZMod 3) := S.image (fun w => w ∘ e)
  have hinj : Function.Injective (fun w : Fin (Fintype.card ι) → ZMod 3 => w ∘ e) := by
    intro w1 w2 h; funext i; simpa using congrFun h (e.symm i)
  refine ⟨C, ?_, ?_⟩
  · intro a ha b hb c hc hsum
    rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.1 hc with ⟨w, hw, rfl⟩
    have hsum' : u + v + w = 0 := by
      funext i; simpa [Function.comp_apply, Pi.add_apply] using congrFun hsum (e.symm i)
    have ⟨huv, hvw⟩ := hS u hu v hv w hw hsum'
    subst huv; subst hvw; exact ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective S hinj, hcard]

/-- **Deterministic Binomial Iso+Active Pooling**:
if `InS` contains disjoint `InIso` (of cardinality `a_iso`, isolated in `InS`) and `InAct`,
and `InAct` admits cap sets of size `≥ c_act * M_act ^ k` in every dimension `k`,
then `InS` admits cap sets of size `≥ c_act * (a_iso + M_act) ^ n` in every dimension `n`. -/
theorem capSet_union_iso_active
    {InS InIso InAct : Vec7 → Prop}
    [DecidablePred InIso] [DecidablePred InAct]
    (hIsoSub : ∀ {v}, InIso v → InS v)
    (hActSub : ∀ {v}, InAct v → InS v)
    (hDisj : ∀ v, ¬(InIso v ∧ InAct v))
    (hIso : ∀ {e u v}, InIso e → InS u → InS v → e + u + v = 0 → u = e ∧ v = e)
    {a_iso : ℕ} (hCardIso : (Finset.univ.filter InIso).card = a_iso)
    {c_act M_act : ℝ}
    (hActCap : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InAct (p i)) ∧ IsVec7Cap C ∧ c_act * M_act ^ k ≤ (C.card : ℝ)) :
    ∀ n : ℕ, ∃ C : Finset (Fin n → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i)) ∧ IsVec7Cap C ∧
      c_act * ((a_iso : ℝ) + M_act) ^ n ≤ (C.card : ℝ) := by
  classical
  intro n
  let IsoSet : Finset Vec7 := Finset.univ.filter InIso
  let Cact : ∀ k : ℕ, Finset (Fin k → Vec7) := fun k => (hActCap k).choose
  have hCact : ∀ k : ℕ, (∀ p ∈ Cact k, ∀ i, InAct (p i)) ∧ IsVec7Cap (Cact k) ∧
      c_act * M_act ^ k ≤ ((Cact k).card : ℝ) := fun k => (hActCap k).choose_spec
  let eCompl : ∀ T : Finset (Fin n), {i : Fin n // i ∉ T} ≃ Fin (Tᶜ.card) := fun T =>
    (Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe Tᶜ))
  let glue (T : Finset (Fin n)) (p : (({i : Fin n // i ∈ T} → Vec7) × (Fin (Tᶜ.card) → Vec7))) :
      Fin n → Vec7 :=
    fun i => if hi : i ∈ T then p.1 ⟨i, hi⟩ else p.2 (eCompl T ⟨i, hi⟩)
  let Dom (T : Finset (Fin n)) :
      Finset (({i : Fin n // i ∈ T} → Vec7) × (Fin (Tᶜ.card) → Vec7)) :=
    (Fintype.piFinset fun _ : {i : Fin n // i ∈ T} => IsoSet) ×ˢ Cact (Tᶜ.card)
  let Slice (T : Finset (Fin n)) : Finset (Fin n → Vec7) := (Dom T).image (glue T)
  have hglue_inj : ∀ T, Function.Injective (glue T) := by
    intro T ⟨a1, b1⟩ ⟨a2, b2⟩ h
    refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun j => ?_)
    · have hi' := congrFun h i; simp only [glue, hi, ↓reduceDIte] at hi'; exact hi'
    · have hj := congrFun h ((eCompl T).symm j).1
      have hnot : ((eCompl T).symm j).1 ∉ T := ((eCompl T).symm j).2
      simp only [glue, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply] at hj; exact hj
  have hSlice_mem : ∀ T (x : Fin n → Vec7), x ∈ Slice T →
      (∀ i ∈ T, InIso (x i)) ∧ (∀ i, i ∉ T → InAct (x i)) := by
    intro T x hx
    rcases Finset.mem_image.1 hx with ⟨⟨a, b⟩, hdom, rfl⟩
    rw [Finset.mem_product, Fintype.mem_piFinset] at hdom
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [glue, hi, ↓reduceDIte]; exact (Finset.mem_filter.1 (hdom.1 ⟨i, hi⟩)).2
    · simp only [glue, hi, ↓reduceDIte]; exact (hCact _).1 b hdom.2 _
  have hSlice_inS : ∀ T x, x ∈ Slice T → ∀ i, InS (x i) := fun T x hx i => by
    have hm := hSlice_mem T x hx
    by_cases hi : i ∈ T
    · exact hIsoSub (hm.1 i hi)
    · exact hActSub (hm.2 i hi)
  have hSlice_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Finset (Fin n))) Slice := by
    intro T1 _ T2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx1 hx2; apply hne; ext i
    have hm1 := hSlice_mem T1 x hx1; have hm2 := hSlice_mem T2 x hx2
    constructor
    · intro hi1; by_contra hi2; exact hDisj (x i) ⟨hm1.1 i hi1, hm2.2 i hi2⟩
    · intro hi2; by_contra hi1; exact hDisj (x i) ⟨hm2.1 i hi2, hm1.2 i hi1⟩
  let C : Finset (Fin n → Vec7) := Finset.univ.biUnion Slice
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx; rcases Finset.mem_biUnion.1 hx with ⟨T, _, hT⟩; exact hSlice_inS T x hT
  · intro x1 hx1 x2 hx2 x3 hx3 hsum
    rcases Finset.mem_biUnion.1 hx1 with ⟨T1, _, hT1⟩
    rcases Finset.mem_biUnion.1 hx2 with ⟨T2, _, hT2⟩
    rcases Finset.mem_biUnion.1 hx3 with ⟨T3, _, hT3⟩
    have hm1 := hSlice_mem T1 x1 hT1; have hm2 := hSlice_mem T2 x2 hT2; have hm3 := hSlice_mem T3 x3 hT3
    have hS1 := hSlice_inS T1 x1 hT1; have hS2 := hSlice_inS T2 x2 hT2; have hS3 := hSlice_inS T3 x3 hT3
    have hT12 : T1 = T2 := by
      ext i; constructor
      · intro hi1
        have heq := hIso (hm1.1 i hi1) (hS2 i) (hS3 i) (congrFun hsum i)
        by_contra hi2; exact hDisj (x2 i) ⟨heq.1.symm ▸ hm1.1 i hi1, hm2.2 i hi2⟩
      · intro hi2
        have hsum2 : x2 i + x3 i + x1 i = 0 := by
          have := congrFun hsum i; simp only [Pi.add_apply] at this; abel_nf at this ⊢; exact this
        have heq := hIso (hm2.1 i hi2) (hS3 i) (hS1 i) hsum2
        by_contra hi1; exact hDisj (x1 i) ⟨heq.2.symm ▸ hm2.1 i hi2, hm1.2 i hi1⟩
    have hT23 : T2 = T3 := by
      ext i; constructor
      · intro hi2
        have hsum2 : x2 i + x3 i + x1 i = 0 := by
          have := congrFun hsum i; simp only [Pi.add_apply] at this; abel_nf at this ⊢; exact this
        have heq := hIso (hm2.1 i hi2) (hS3 i) (hS1 i) hsum2
        by_contra hi3; exact hDisj (x3 i) ⟨heq.1.symm ▸ hm2.1 i hi2, hm3.2 i hi3⟩
      · intro hi3
        have hsum3 : x3 i + x1 i + x2 i = 0 := by
          have := congrFun hsum i; simp only [Pi.add_apply] at this; abel_nf at this ⊢; exact this
        have heq := hIso (hm3.1 i hi3) (hS1 i) (hS2 i) hsum3
        by_contra hi2; exact hDisj (x2 i) ⟨heq.2.symm ▸ hm3.1 i hi3, hm2.2 i hi2⟩
    subst hT12; subst hT23
    rcases Finset.mem_image.1 hT1 with ⟨⟨a1, b1⟩, hdom1, rfl⟩
    rcases Finset.mem_image.1 hT2 with ⟨⟨a2, b2⟩, hdom2, rfl⟩
    rcases Finset.mem_image.1 hT3 with ⟨⟨a3, b3⟩, hdom3, rfl⟩
    rw [Finset.mem_product] at hdom1 hdom2 hdom3
    have hb_sum : b1 + b2 + b3 = 0 := by
      funext j; have hnot := ((eCompl T1).symm j).2; have hi := congrFun hsum ((eCompl T1).symm j).1
      simpa [glue, hnot, Pi.add_apply, Subtype.coe_eta, Equiv.apply_symm_apply] using hi
    have ⟨hb12, hb23⟩ := (hCact _).2.1 b1 hdom1.2 b2 hdom2.2 b3 hdom3.2 hb_sum
    have ha_eq : ∀ i (hi : i ∈ T1), a1 ⟨i, hi⟩ = a2 ⟨i, hi⟩ ∧ a2 ⟨i, hi⟩ = a3 ⟨i, hi⟩ := fun i hi => by
      have heq := hIso (hm1.1 i hi) (hS2 i) (hS3 i) (congrFun hsum i)
      simp only [glue, hi, ↓reduceDIte] at heq; exact ⟨heq.1.symm, heq.1.trans heq.2.symm⟩
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · by_cases hi : i ∈ T1
      · simp only [glue, hi, ↓reduceDIte]; exact (ha_eq i hi).1
      · simp only [glue, hi, ↓reduceDIte]; rw [hb12]
    · by_cases hi : i ∈ T1
      · simp only [glue, hi, ↓reduceDIte]; exact (ha_eq i hi).2
      · simp only [glue, hi, ↓reduceDIte]; rw [hb23]
  · rw [Finset.card_biUnion hSlice_disj, Nat.cast_sum]
    have hcard_slice : ∀ T : Finset (Fin n),
        c_act * (a_iso : ℝ) ^ T.card * M_act ^ Tᶜ.card ≤ ((Slice T).card : ℝ) := by
      intro T
      rw [Finset.card_image_of_injective _ (hglue_inj T), Finset.card_product,
        Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        hCardIso, Nat.cast_mul, Nat.cast_pow]
      have h2 := (hCact (Tᶜ.card)).2.2
      calc c_act * (a_iso : ℝ) ^ T.card * M_act ^ Tᶜ.card
          = (a_iso : ℝ) ^ T.card * (c_act * M_act ^ Tᶜ.card) := by ring
        _ ≤ (a_iso : ℝ) ^ T.card * ((Cact Tᶜ.card).card : ℝ) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)
    have hbinom : ((a_iso : ℝ) + M_act) ^ n =
        ∑ T : Finset (Fin n), (a_iso : ℝ) ^ T.card * M_act ^ Tᶜ.card := by
      have h1 : ((a_iso : ℝ) + M_act) ^ n = ∏ _i : Fin n, ((a_iso : ℝ) + M_act) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Finset.prod_const, Finset.sdiff_eq_inter_compl, Finset.univ_inter]
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    calc c_act * ((a_iso : ℝ) ^ T.card * M_act ^ Tᶜ.card)
        = c_act * (a_iso : ℝ) ^ T.card * M_act ^ Tᶜ.card := by ring
      _ ≤ _ := hcard_slice T

/-- Helper: monotonicity of finite products of nonnegative reals. -/
lemma prod_le_prod_real {α : Type*} [DecidableEq α] (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    exact mul_le_mul hga (ih hfs fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hps (le_trans hfa hga)

/-- **Single-word deterministic fiber pullback**: for a fixed color word `w : Fin n → ZMod 3`,
assembles a cap set `C ⊆ (Fin n → Vec7)` lying strictly inside the `w`-fiber with
`C.card ≥ (c0 * c1 * c2) * V ^ n * wtWord (fun _ => Z / V) w`. -/
lemma fiber_pullback_word
    {InS : Vec7 → Prop} {φ : Vec7 → ZMod 3}
    {c0 c1 c2 Z V : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hV : 0 < V)
    (hFib0 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 0) ∧ IsVec7Cap C ∧ c0 * Z ^ k ≤ (C.card : ℝ))
    (hFib1 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 1) ∧ IsVec7Cap C ∧ c1 * (V / 2) ^ k ≤ (C.card : ℝ))
    (hFib2 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 2) ∧ IsVec7Cap C ∧ c2 * (V / 2) ^ k ≤ (C.card : ℝ))
    {n : ℕ} (w : Fin n → ZMod 3) :
    ∃ C : Finset (Fin n → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = w i) ∧ IsVec7Cap C ∧
      (c0 * c1 * c2) * V ^ n * wtWord (fun _ => Z / V) w ≤ (C.card : ℝ) := by
  classical
  let idxSet (c : ZMod 3) : Finset (Fin n) := Finset.univ.filter fun i => w i = c
  rcases hFib0 (idxSet 0).card with ⟨F0, hF0m, hF0c, hF0sz⟩
  rcases hFib1 (idxSet 1).card with ⟨F1, hF1m, hF1c, hF1sz⟩
  rcases hFib2 (idxSet 2).card with ⟨F2, hF2m, hF2c, hF2sz⟩
  let eIdx (c : ZMod 3) : {i : Fin n // w i = c} ≃ Fin (idxSet c).card :=
    (Equiv.subtypeEquivRight fun i => by simp [idxSet]).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe (idxSet c)))
  let glue (p : ((Fin (idxSet 0).card → Vec7) × (Fin (idxSet 1).card → Vec7)) ×
      (Fin (idxSet 2).card → Vec7)) : Fin n → Vec7 :=
    fun i =>
      if h0 : w i = 0 then p.1.1 (eIdx 0 ⟨i, h0⟩)
      else if h1 : w i = 1 then p.1.2 (eIdx 1 ⟨i, h1⟩)
      else p.2 (eIdx 2 ⟨i, by rcases zmod3_cases (w i) with h | h | h <;> simp_all⟩)
  have hglue_inj : Function.Injective glue := by
    intro ⟨⟨a1, b1⟩, c1'⟩ ⟨⟨a2, b2⟩, c2'⟩ h
    refine Prod.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) (funext fun j => ?_)
    · have h0 : w ((eIdx 0).symm j).1 = 0 := ((eIdx 0).symm j).2
      simpa [glue, h0, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun h ((eIdx 0).symm j).1
    · have h1 : w ((eIdx 1).symm j).1 = 1 := ((eIdx 1).symm j).2
      have h0 : w ((eIdx 1).symm j).1 ≠ 0 := by rw [h1]; decide
      simpa [glue, h0, h1, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun h ((eIdx 1).symm j).1
    · have h2 : w ((eIdx 2).symm j).1 = 2 := ((eIdx 2).symm j).2
      have h0 : w ((eIdx 2).symm j).1 ≠ 0 := by rw [h2]; decide
      have h1 : w ((eIdx 2).symm j).1 ≠ 1 := by rw [h2]; decide
      simpa [glue, h0, h1, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun h ((eIdx 2).symm j).1
  let C : Finset (Fin n → Vec7) := ((F0 ×ˢ F1) ×ˢ F2).image glue
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx i
    rcases Finset.mem_image.1 hx with ⟨⟨⟨a, b⟩, c'⟩, hdom, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at hdom
    dsimp only [glue]
    by_cases h0 : w i = 0
    · simp only [h0, ↓reduceDIte]; exact hF0m a hdom.1.1 _
    · by_cases h1 : w i = 1
      · simp only [h1, ↓reduceDIte]; exact hF1m b hdom.1.2 _
      · have h2 : w i = 2 := by rcases zmod3_cases (w i) with h | h | h <;> simp_all
        simp only [h0, h1, ↓reduceDIte]
        exact ⟨(hF2m c' hdom.2 _).1, (hF2m c' hdom.2 _).2.trans h2.symm⟩
  · intro x1 hx1 x2 hx2 x3 hx3 hsum
    rcases Finset.mem_image.1 hx1 with ⟨⟨⟨a1, b1⟩, c1'⟩, hdom1, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨⟨⟨a2, b2⟩, c2'⟩, hdom2, rfl⟩
    rcases Finset.mem_image.1 hx3 with ⟨⟨⟨a3, b3⟩, c3'⟩, hdom3, rfl⟩
    rw [Finset.mem_product, Finset.mem_product] at hdom1 hdom2 hdom3
    have ha_sum : a1 + a2 + a3 = 0 := funext fun j => by
      have h0 : w ((eIdx 0).symm j).1 = 0 := ((eIdx 0).symm j).2
      simpa [glue, h0, Pi.add_apply, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun hsum ((eIdx 0).symm j).1
    have hb_sum : b1 + b2 + b3 = 0 := funext fun j => by
      have h1 : w ((eIdx 1).symm j).1 = 1 := ((eIdx 1).symm j).2
      have h0 : w ((eIdx 1).symm j).1 ≠ 0 := by rw [h1]; decide
      simpa [glue, h0, h1, Pi.add_apply, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun hsum ((eIdx 1).symm j).1
    have hc_sum : c1' + c2' + c3' = 0 := funext fun j => by
      have h2 : w ((eIdx 2).symm j).1 = 2 := ((eIdx 2).symm j).2
      have h0 : w ((eIdx 2).symm j).1 ≠ 0 := by rw [h2]; decide
      have h1 : w ((eIdx 2).symm j).1 ≠ 1 := by rw [h2]; decide
      simpa [glue, h0, h1, Pi.add_apply, Subtype.coe_eta, Equiv.apply_symm_apply] using congrFun hsum ((eIdx 2).symm j).1
    have ⟨ha12, ha23⟩ := hF0c a1 hdom1.1.1 a2 hdom2.1.1 a3 hdom3.1.1 ha_sum
    have ⟨hb12, hb23⟩ := hF1c b1 hdom1.1.2 b2 hdom2.1.2 b3 hdom3.1.2 hb_sum
    have ⟨hc12, hc23⟩ := hF2c c1' hdom1.2 c2' hdom2.2 c3' hdom3.2 hc_sum
    subst ha12; subst ha23; subst hb12; subst hb23; subst hc12; subst hc23
    exact ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective _ hglue_inj, Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
    have hdisj01 : Disjoint (idxSet 0) (idxSet 1) := by
      rw [Finset.disjoint_left]; intro i hi0 hi1
      simp only [idxSet, Finset.mem_filter] at hi0 hi1; rw [hi0.2] at hi1; exact absurd hi1.2 (by decide)
    have hdisj012 : Disjoint (idxSet 0 ∪ idxSet 1) (idxSet 2) := by
      rw [Finset.disjoint_left]; intro i hi01 hi2
      simp only [Finset.mem_union, idxSet, Finset.mem_filter] at hi01 hi2
      rcases hi01 with h | h <;> [rw [h.2] at hi2; rw [h.2] at hi2] <;> exact absurd hi2.2 (by decide)
    have hunion : (Finset.univ : Finset (Fin n)) = idxSet 0 ∪ idxSet 1 ∪ idxSet 2 := by
      ext i; simp only [Finset.mem_union, idxSet, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      rcases zmod3_cases (w i) with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have hpart : (idxSet 0).card + (idxSet 1).card + (idxSet 2).card = n := by
      have hc := congrArg Finset.card hunion
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj012,
        Finset.card_union_of_disjoint hdisj01] at hc
      exact hc.symm
    have hwt : V ^ n * wtWord (fun _ => Z / V) w =
        Z ^ (idxSet 0).card * (V / 2) ^ (idxSet 1).card * (V / 2) ^ (idxSet 2).card := by
      have hprod : wtWord (fun _ => Z / V) w =
          (Z / V) ^ (idxSet 0).card * (1 / 2 : ℝ) ^ (idxSet 1).card * (1 / 2 : ℝ) ^ (idxSet 2).card := by
        unfold wtWord; rw [hunion, Finset.prod_union hdisj012, Finset.prod_union hdisj01]
        have hp0 : ∏ i ∈ idxSet 0, wtSym (Z / V) (w i) = (Z / V) ^ (idxSet 0).card := by
          rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi => by simp [wtSym, (Finset.mem_filter.1 hi).2]
        have hp1 : ∏ i ∈ idxSet 1, wtSym (Z / V) (w i) = (1 / 2 : ℝ) ^ (idxSet 1).card := by
          rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi => ?_
          have hwi : w i = 1 := (Finset.mem_filter.1 hi).2
          simp [wtSym, show w i ≠ 0 by rw [hwi]; decide]
        have hp2 : ∏ i ∈ idxSet 2, wtSym (Z / V) (w i) = (1 / 2 : ℝ) ^ (idxSet 2).card := by
          rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi => ?_
          have hwi : w i = 2 := (Finset.mem_filter.1 hi).2
          simp [wtSym, show w i ≠ 0 by rw [hwi]; decide]
        rw [hp0, hp1, hp2]
      have hVn : V ^ n = V ^ (idxSet 0).card * V ^ (idxSet 1).card * V ^ (idxSet 2).card := by
        rw [← pow_add, ← pow_add, hpart]
      rw [hprod, hVn]; have hVne : V ≠ 0 := hV.ne'; simp only [div_pow]; field_simp [hVne]; simp
    calc (c0 * c1 * c2) * V ^ n * wtWord (fun _ => Z / V) w
        = (c0 * Z ^ (idxSet 0).card) * (c1 * (V / 2) ^ (idxSet 1).card) *
          (c2 * (V / 2) ^ (idxSet 2).card) := by rw [mul_assoc, hwt]; ring
      _ ≤ (F0.card : ℝ) * (F1.card : ℝ) * (F2.card : ℝ) := by
          have h01 : c0 * Z ^ (idxSet 0).card * (c1 * (V / 2) ^ (idxSet 1).card) ≤
              (F0.card : ℝ) * (F1.card : ℝ) :=
            mul_le_mul hF0sz hF1sz (mul_nonneg hc1 (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
          exact mul_le_mul h01 hF2sz (mul_nonneg hc2 (pow_nonneg (by linarith) _))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **Deterministic Symmetric Fiber Pullback — single alphabet**:
lifts a weighted cap set `W ⊆ (Fin n → ZMod 3)` through `(InS, φ)` into `InS^n`. -/
theorem fiber_pullback_one
    {InS : Vec7 → Prop} {φ : Vec7 → ZMod 3}
    (hZeroSum : ∀ {u v w}, InS u → InS v → InS w → u + v + w = 0 → φ u + φ v + φ w = 0)
    {c0 c1 c2 Z V : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hV : 0 < V)
    (hFib0 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 0) ∧ IsVec7Cap C ∧ c0 * Z ^ k ≤ (C.card : ℝ))
    (hFib1 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 1) ∧ IsVec7Cap C ∧ c1 * (V / 2) ^ k ≤ (C.card : ℝ))
    (hFib2 : ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i) ∧ φ (p i) = 2) ∧ IsVec7Cap C ∧ c2 * (V / 2) ^ k ≤ (C.card : ℝ))
    {n : ℕ} {W : Finset (Fin n → ZMod 3)} (hW : IsGenCapSet W) :
    ∃ C : Finset (Fin n → Vec7),
      (∀ p ∈ C, ∀ i, InS (p i)) ∧ IsVec7Cap C ∧
      (c0 * c1 * c2) * V ^ n * wtSet (fun _ => Z / V) W ≤ (C.card : ℝ) := by
  classical
  let Fib (w : Fin n → ZMod 3) : Finset (Fin n → Vec7) :=
    (fiber_pullback_word hc1 hc2 hV hFib0 hFib1 hFib2 w).choose
  have hFib : ∀ w, (∀ p ∈ Fib w, ∀ i, InS (p i) ∧ φ (p i) = w i) ∧ IsVec7Cap (Fib w) ∧
      (c0 * c1 * c2) * V ^ n * wtWord (fun _ => Z / V) w ≤ ((Fib w).card : ℝ) :=
    fun w => (fiber_pullback_word hc1 hc2 hV hFib0 hFib1 hFib2 w).choose_spec
  have hdisj : Set.PairwiseDisjoint (W : Set (Fin n → ZMod 3)) Fib := by
    intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hx1 hx2; apply hne; funext i
    exact ((hFib w1).1 x hx1 i).2.symm.trans ((hFib w2).1 x hx2 i).2
  refine ⟨W.biUnion Fib, ?_, ?_, ?_⟩
  · intro x hx i; rcases Finset.mem_biUnion.1 hx with ⟨w, _, hxw⟩; exact ((hFib w).1 x hxw i).1
  · intro x1 hx1 x2 hx2 x3 hx3 hsum
    rcases Finset.mem_biUnion.1 hx1 with ⟨w1, hw1, hxw1⟩
    rcases Finset.mem_biUnion.1 hx2 with ⟨w2, hw2, hxw2⟩
    rcases Finset.mem_biUnion.1 hx3 with ⟨w3, hw3, hxw3⟩
    have hw_sum : w1 + w2 + w3 = 0 := funext fun i => by
      have h1 := (hFib w1).1 x1 hxw1 i; have h2 := (hFib w2).1 x2 hxw2 i; have h3 := (hFib w3).1 x3 hxw3 i
      simpa [Pi.add_apply, h1.2, h2.2, h3.2] using hZeroSum h1.1 h2.1 h3.1 (congrFun hsum i)
    have ⟨h12, h23⟩ := hW w1 hw1 w2 hw2 w3 hw3 hw_sum
    subst h12; subst h23; exact (hFib w1).2.1 x1 hxw1 x2 hxw2 x3 hxw3 hsum
  · rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    unfold wtSet; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => (hFib w).2.2

/-- Helper: a single fixed cap set `S ⊆ Vec7` yields cap sets of size `S.card ^ k` in `Fin k → Vec7`. -/
lemma single_capSet_pow {P : Vec7 → Prop} [DecidablePred P]
    (hCap : IsCapSet (Finset.univ.filter P)) {m : ℕ} (hCard : (Finset.univ.filter P).card = m) :
    ∀ k : ℕ, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, P (p i)) ∧ IsVec7Cap C ∧ (1 : ℝ) * (m : ℝ) ^ k ≤ (C.card : ℝ) := by
  intro k
  let S := Finset.univ.filter P
  refine ⟨Fintype.piFinset fun _ : Fin k => S, ?_, ?_, ?_⟩
  · intro p hp i; exact (Finset.mem_filter.1 ((Fintype.mem_piFinset.1 hp) i)).2
  · intro a ha b hb c hc hsum
    have hpt : ∀ i : Fin k, a i = b i ∧ b i = c i := fun i =>
      hCap (a i) ((Fintype.mem_piFinset.1 ha) i) (b i) ((Fintype.mem_piFinset.1 hb) i)
           (c i) ((Fintype.mem_piFinset.1 hc) i) (congrFun hsum i)
    exact ⟨funext fun i => (hpt i).1, funext fun i => (hpt i).2⟩
  · rw [Fintype.card_piFinset_const, hCard, one_mul, Nat.cast_pow]

/-- **Two-Alphabet Fiber Pullback → `IsValidOpenCap`**:
lifts a two-weight cap set `W ⊆ (Fin A ⊕ Fin B → ZMod 3)` through `(InA, φA)` and `(InB, φB)`
directly into `IsValidOpenCap InA InB A B C`. -/
theorem fiber_pullback_two
    {InA InB : Vec7 → Prop} {φA φB : Vec7 → ZMod 3}
    (hZeroA : ∀ {u v w}, InA u → InA v → InA w → u + v + w = 0 → φA u + φA v + φA w = 0)
    (hZeroB : ∀ {u v w}, InB u → InB v → InB w → u + v + w = 0 → φB u + φB v + φB w = 0)
    {cA0 cA1 cA2 ZA VA cB0 cB1 cB2 ZB VB : ℝ}
    (hcA1 : 0 ≤ cA1) (hcA2 : 0 ≤ cA2) (hVA : 0 < VA)
    (hcB0 : 0 ≤ cB0) (hcB1 : 0 ≤ cB1) (hcB2 : 0 ≤ cB2) (hZB : 0 ≤ ZB) (hVB : 0 < VB)
    (hFA0 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InA (p i) ∧ φA (p i) = 0) ∧ IsVec7Cap C ∧ cA0 * ZA ^ k ≤ (C.card : ℝ))
    (hFA1 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InA (p i) ∧ φA (p i) = 1) ∧ IsVec7Cap C ∧ cA1 * (VA / 2) ^ k ≤ (C.card : ℝ))
    (hFA2 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InA (p i) ∧ φA (p i) = 2) ∧ IsVec7Cap C ∧ cA2 * (VA / 2) ^ k ≤ (C.card : ℝ))
    (hFB0 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InB (p i) ∧ φB (p i) = 0) ∧ IsVec7Cap C ∧ cB0 * ZB ^ k ≤ (C.card : ℝ))
    (hFB1 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InB (p i) ∧ φB (p i) = 1) ∧ IsVec7Cap C ∧ cB1 * (VB / 2) ^ k ≤ (C.card : ℝ))
    (hFB2 : ∀ k, ∃ C : Finset (Fin k → Vec7),
      (∀ p ∈ C, ∀ i, InB (p i) ∧ φB (p i) = 2) ∧ IsVec7Cap C ∧ cB2 * (VB / 2) ^ k ≤ (C.card : ℝ))
    {A B : ℕ} {W : Finset (Fin A ⊕ Fin B → ZMod 3)} (hW : IsGenCapSet W) :
    ∃ C : Finset ((Fin A → Vec7) × (Fin B → Vec7)),
      IsValidOpenCap InA InB A B C ∧
      (cA0 * cA1 * cA2) * (cB0 * cB1 * cB2) * VA ^ A * VB ^ B *
        wtSet (Sum.elim (fun _ => ZA / VA) (fun _ => ZB / VB)) W ≤ (C.card : ℝ) := by
  classical
  let FibA (u : Fin A → ZMod 3) : Finset (Fin A → Vec7) :=
    (fiber_pullback_word hcA1 hcA2 hVA hFA0 hFA1 hFA2 u).choose
  let FibB (v : Fin B → ZMod 3) : Finset (Fin B → Vec7) :=
    (fiber_pullback_word hcB1 hcB2 hVB hFB0 hFB1 hFB2 v).choose
  have hFibA : ∀ u, (∀ p ∈ FibA u, ∀ i, InA (p i) ∧ φA (p i) = u i) ∧ IsVec7Cap (FibA u) ∧
      (cA0 * cA1 * cA2) * VA ^ A * wtWord (fun _ => ZA / VA) u ≤ ((FibA u).card : ℝ) :=
    fun u => (fiber_pullback_word hcA1 hcA2 hVA hFA0 hFA1 hFA2 u).choose_spec
  have hFibB : ∀ v, (∀ p ∈ FibB v, ∀ j, InB (p j) ∧ φB (p j) = v j) ∧ IsVec7Cap (FibB v) ∧
      (cB0 * cB1 * cB2) * VB ^ B * wtWord (fun _ => ZB / VB) v ≤ ((FibB v).card : ℝ) :=
    fun v => (fiber_pullback_word hcB1 hcB2 hVB hFB0 hFB1 hFB2 v).choose_spec
  let Fib (w : Fin A ⊕ Fin B → ZMod 3) : Finset ((Fin A → Vec7) × (Fin B → Vec7)) :=
    FibA (w ∘ Sum.inl) ×ˢ FibB (w ∘ Sum.inr)
  have hdisj : Set.PairwiseDisjoint (W : Set (Fin A ⊕ Fin B → ZMod 3)) Fib := by
    intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2; rw [Finset.mem_product] at h1 h2; apply hne; funext s; cases s with
    | inl i => exact ((hFibA _).1 a h1.1 i).2.symm.trans ((hFibA _).1 a h2.1 i).2
    | inr j => exact ((hFibB _).1 b h1.2 j).2.symm.trans ((hFibB _).1 b h2.2 j).2
  refine ⟨W.biUnion Fib, ⟨?_, ?_⟩, ?_⟩
  · intro ⟨a, b⟩ hp; rcases Finset.mem_biUnion.1 hp with ⟨w, _, hw⟩
    rw [Finset.mem_product] at hw
    exact ⟨fun i => ((hFibA _).1 a hw.1 i).1, fun j => ((hFibB _).1 b hw.2 j).1⟩
  · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 ⟨a3, b3⟩ hp3 hsumA hsumB
    rcases Finset.mem_biUnion.1 hp1 with ⟨w1, hw1, h1⟩
    rcases Finset.mem_biUnion.1 hp2 with ⟨w2, hw2, h2⟩
    rcases Finset.mem_biUnion.1 hp3 with ⟨w3, hw3, h3⟩
    rw [Finset.mem_product] at h1 h2 h3
    have hw_sum : w1 + w2 + w3 = 0 := funext fun s => by cases s with
      | inl i =>
        have ha1 := (hFibA _).1 a1 h1.1 i; have ha2 := (hFibA _).1 a2 h2.1 i; have ha3 := (hFibA _).1 a3 h3.1 i
        simpa [Pi.add_apply, Function.comp_apply, ha1.2, ha2.2, ha3.2] using hZeroA ha1.1 ha2.1 ha3.1 (congrFun hsumA i)
      | inr j =>
        have hb1 := (hFibB _).1 b1 h1.2 j; have hb2 := (hFibB _).1 b2 h2.2 j; have hb3 := (hFibB _).1 b3 h3.2 j
        simpa [Pi.add_apply, Function.comp_apply, hb1.2, hb2.2, hb3.2] using hZeroB hb1.1 hb2.1 hb3.1 (congrFun hsumB j)
    have ⟨h12, h23⟩ := hW w1 hw1 w2 hw2 w3 hw3 hw_sum
    subst h12; subst h23
    have ⟨ha12, ha23⟩ := (hFibA _).2.1 a1 h1.1 a2 h2.1 a3 h3.1 hsumA
    have ⟨hb12, hb23⟩ := (hFibB _).2.1 b1 h1.2 b2 h2.2 b3 h3.2 hsumB
    exact ⟨Prod.ext ha12 hb12, Prod.ext ha23 hb23⟩
  · rw [Finset.card_biUnion hdisj, Nat.cast_sum]; unfold wtSet; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Finset.card_product, Nat.cast_mul]
    have hprod_wt : wtWord (Sum.elim (fun _ => ZA / VA) (fun _ => ZB / VB)) w =
        wtWord (fun _ => ZA / VA) (w ∘ Sum.inl) * wtWord (fun _ => ZB / VB) (w ∘ Sum.inr) := by
      unfold wtWord; rw [Fintype.prod_sum_type]; rfl
    rw [hprod_wt]
    have hA := (hFibA (w ∘ Sum.inl)).2.2
    have hB := (hFibB (w ∘ Sum.inr)).2.2
    have hB_nn : 0 ≤ (cB0 * cB1 * cB2) * VB ^ B * wtWord (fun _ => ZB / VB) (w ∘ Sum.inr) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcB0 hcB1) hcB2) (pow_nonneg hVB.le B))
        (wtWord_nonneg (fun _ => div_nonneg hZB hVB.le) _)
    calc (cA0 * cA1 * cA2) * (cB0 * cB1 * cB2) * VA ^ A * VB ^ B *
          (wtWord (fun _ => ZA / VA) (w ∘ Sum.inl) * wtWord (fun _ => ZB / VB) (w ∘ Sum.inr))
        = ((cA0 * cA1 * cA2) * VA ^ A * wtWord (fun _ => ZA / VA) (w ∘ Sum.inl)) *
          ((cB0 * cB1 * cB2) * VB ^ B * wtWord (fun _ => ZB / VB) (w ∘ Sum.inr)) := by ring
      _ ≤ ((FibA (w ∘ Sum.inl)).card : ℝ) * ((FibB (w ∘ Sum.inr)).card : ℝ) :=
          mul_le_mul hA hB hB_nn (Nat.cast_nonneg _)

/-- Shared remainder cap-set padding bound: `(1 / max 1 (2 * r)) ^ R * r ^ rem ≤ (1 / 2) ^ rem`. -/
lemma inv_cap_pow_mul_le_half {r : ℝ} (hr : 0 < r) {rem R : ℕ} (hrem : rem ≤ R) :
    (1 / max (1 : ℝ) (2 * r)) ^ R * r ^ rem ≤ (1 / 2 : ℝ) ^ rem := by
  let rCap := max (1 : ℝ) (2 * r)
  have hrCap1 : 1 ≤ rCap := le_max_left _ _
  have hrCap0 : 0 < rCap := lt_of_lt_of_le zero_lt_one hrCap1
  have h1 : (1 / rCap) ^ R ≤ (1 / rCap) ^ rem :=
    pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hrCap1 hrCap0.le) hrem
  have h2 : (1 / rCap) * r ≤ 1 / 2 := by
    have hle : 2 * r ≤ rCap := le_max_right _ _
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hrCap0 (by norm_num)]; linarith
  have h3 : ((1 / rCap) * r) ^ rem ≤ (1 / 2 : ℝ) ^ rem := pow_le_pow_left₀ (by positivity) h2 rem
  rw [mul_pow] at h3
  exact le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.le rem)) h3

/-- Shared index-splitting equivalence `Fin (a * b * c) ≃ Fin b × Fin c × Fin a`. -/
def equivFinMul3 (a b c : ℕ) : Fin (a * b * c) ≃ Fin b × Fin c × Fin a :=
  (finCongr (by ring : a * b * c = b * (c * a))).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm))

/-- Sum of a two-piece step function `if r.val < a then x else y` on `Fin (a + b)`. -/
lemma sum_ite_lt_fin (a b : ℕ) (x y : ℝ) :
    ∑ r : Fin (a + b), (if r.val < a then x else y) = (a : ℝ) * x + (b : ℝ) * y := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m := a) (n := b)), Fintype.sum_sum_type]
  have h1 : ∑ i : Fin a, (if (finSumFinEquiv (m := a) (n := b) (Sum.inl i)).val < a then x else y) = (a : ℝ) * x := by
    calc ∑ i : Fin a, _ = ∑ _i : Fin a, x := Finset.sum_congr rfl fun i _ => by simp [finSumFinEquiv, i.isLt]
      _ = (a : ℝ) * x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j : Fin b, (if (finSumFinEquiv (m := a) (n := b) (Sum.inr j)).val < a then x else y) = (b : ℝ) * y := by
    calc ∑ j : Fin b, _ = ∑ _j : Fin b, y := Finset.sum_congr rfl fun j _ => by
          have hge : ¬(a + j.val < a) := by omega
          simp [finSumFinEquiv, hge]
      _ = (b : ℝ) * y := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]

end

end C4aCapSet
