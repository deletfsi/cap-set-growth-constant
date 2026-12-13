module

public import CapSetLowerBound.Gadget28Sync

/-!
# Spectral Transfer Matrix and 2-Vector Bound

Defines `Alphabet7DSpec`, the inductive `levelStep` / `levelSlot` construction over `AdmittedWalk`,
the exact 2×2 transfer matrix `K_exact`, generating function identities, and Theorem 4.1
(`spectral_lower_bound_AB28`).
-/

@[expose] public section

namespace C4aCapSet

section

/-- Packaged 7D two-color alphabet specification (`U_iso`, `U_act`, `M`). -/
structure Alphabet7DSpec where
  ValidA : Vec7 → Prop
  ValidB : Vec7 → Prop
  uIso : Fin 64 → Vec7
  uIso_inj : Function.Injective uIso
  disj : ∀ i v, ValidB v → uIso i ≠ v
  color_excl : ∀ m1 m2 u, ValidA m1 → ValidA m2 →
    ((∃ i, u = uIso i) ∨ ValidB u) → m1 + m2 + u ≠ 0
  iso_line : ∀ i u2 u3,
    ((∃ j, u2 = uIso j) ∨ ValidB u2) →
    ((∃ k, u3 = uIso k) ∨ ValidB u3) →
    uIso i + u2 + u3 = 0 → u2 = uIso i ∧ u3 = uIso i

def Alphabet7DSpec.toSlot (A7 : Alphabet7DSpec) : TwoColorSlot A7.ValidA A7.ValidB Vec7 :=
  alphabet7DSlot A7.ValidA A7.ValidB A7.uIso A7.uIso_inj A7.disj A7.color_excl A7.iso_line

noncomputable instance instFintypeAdmittedWalk : Fintype AdmittedWalk :=
  Fintype.ofFinite AdmittedWalk

def posOut : Fin 28 × Fin 6 := (⟨0, by omega⟩, ⟨5, by omega⟩)
def posEmb : Fin 28 × Fin 6 := (⟨27, by omega⟩, ⟨2, by omega⟩)
def walkOutColor (w : AdmittedWalk) : Bool := !(walkWord w posOut)
def walkEmbColor (w : AdmittedWalk) : Bool := walkWord w posEmb

inductive PosKind where
  | out | emb | slot7 | scal1
  deriving DecidableEq

def posKind (p : Fin 28 × Fin 6) : PosKind :=
  if p = posOut then PosKind.out
  else if p = posEmb then PosKind.emb
  else if p.2.1 < 5 then PosKind.slot7
  else PosKind.scal1

lemma posKind_out : posKind posOut = PosKind.out := rfl
lemma posKind_emb : posKind posEmb = PosKind.emb := rfl

abbrev OtherPos := {p : Fin 28 × Fin 6 // p ≠ posOut}

def kindDim (n : ℕ) : PosKind → ℕ
  | PosKind.out => 1 | PosKind.emb => 1000 * n | PosKind.slot7 => 7 | PosKind.scal1 => 1

def otherDim (n : ℕ) (p : OtherPos) : ℕ := kindDim n (posKind p.1)

lemma sum_otherDim (n : ℕ) : ∑ p : OtherPos, otherDim n p = 1000 * (n + 1) := by
  have hbase : ∑ p : Fin 28 × Fin 6, (if p.2.1 < 5 then (7 : ℕ) else 1) = 1008 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ _ : Fin 28, ∑ j : Fin 6, (if j.1 < 5 then (7 : ℕ) else 1) = 36 := fun _ => by decide
    rw [Finset.sum_congr rfl fun t _ => hinner t]; simp
  have hdiff : ∑ p : Fin 28 × Fin 6, kindDim n (posKind p) + 7 =
      1000 * n + ∑ p : Fin 28 × Fin 6, (if p.2.1 < 5 then (7 : ℕ) else 1) := by
    have hsplit : ∀ p : Fin 28 × Fin 6,
        kindDim n (posKind p) + (if p = posEmb then 7 else 0) =
        (if p = posEmb then 1000 * n else 0) + (if p.2.1 < 5 then 7 else 1) := by
      intro p
      by_cases hO : p = posOut
      · subst hO
        have hne : posOut ≠ posEmb := by decide
        have h5 : ¬(posOut.2.1 < 5) := by decide
        simp [posKind_out, kindDim, hne, h5]
      · by_cases hE : p = posEmb
        · subst hE; have h5 : posEmb.2.1 < 5 := by decide
          simp [posKind_emb, kindDim, h5]
        · unfold posKind; simp only [hO, hE, ↓reduceIte]
          by_cases h5 : p.2.1 < 5 <;> simp [h5, kindDim]
    have hsum := Finset.sum_congr rfl fun p (_ : p ∈ Finset.univ) => hsplit p
    simp only [Finset.sum_add_distrib] at hsum
    have he7 : ∑ p : Fin 28 × Fin 6, (if p = posEmb then (7 : ℕ) else 0) = 7 := by simp
    have heN : ∑ p : Fin 28 × Fin 6, (if p = posEmb then 1000 * n else 0) = 1000 * n := by simp
    rw [he7, heN] at hsum; exact hsum
  have hfull : ∑ p : Fin 28 × Fin 6, kindDim n (posKind p) = 1000 * (n + 1) + 1 := by omega
  have herase : kindDim n (posKind posOut) + ∑ p ∈ Finset.univ.erase posOut, kindDim n (posKind p) =
      ∑ p : Fin 28 × Fin 6, kindDim n (posKind p) :=
    Finset.add_sum_erase Finset.univ (fun p => kindDim n (posKind p)) (Finset.mem_univ posOut)
  have hsub : ∑ p : OtherPos, otherDim n p = ∑ p ∈ Finset.univ.erase posOut, kindDim n (posKind p) :=
    (Finset.sum_subtype (Finset.univ.erase posOut) (fun _ => by simp) (fun p => kindDim n (posKind p))).symm
  have hout1 : kindDim n (posKind posOut) = 1 := rfl
  omega

def zmod3ToFin1 : ZMod 3 ≃+ (Fin 1 → ZMod 3) where
  toFun := fun x _ => x
  invFun := fun f => f ⟨0, by omega⟩
  left_inv := fun _ => rfl
  right_inv := fun f => funext fun i => by fin_cases i; rfl
  map_add' := fun _ _ => rfl

noncomputable def otherSpaceEquiv (n : ℕ) :
    (∀ p : OtherPos, Fin (otherDim n p) → ZMod 3) ≃+ (Fin (1000 * (n + 1)) → ZMod 3) := by
  have hcard : Fintype.card (Σ p : OtherPos, Fin (otherDim n p)) = 1000 * (n + 1) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_otherDim n
  let e : (Σ p : OtherPos, Fin (otherDim n p)) ≃ Fin (1000 * (n + 1)) :=
    Fintype.equivFinOfCardEq hcard
  exact
    { toFun := fun f k => f (e.symm k).1 (e.symm k).2
      invFun := fun g p i => g (e ⟨p, i⟩)
      left_inv := fun f => by
        funext p i
        let g : (Σ q : OtherPos, Fin (otherDim n q)) → ZMod 3 := fun s => f s.1 s.2
        exact congrArg g (e.symm_apply_apply ⟨p, i⟩)
      right_inv := fun g => by funext k; simp [Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl }

def kindSpace (n : ℕ) : PosKind → Type
  | PosKind.out => ZMod 3
  | PosKind.emb => Fin (1000 * n) → ZMod 3
  | PosKind.slot7 => Vec7
  | PosKind.scal1 => ZMod 3

instance kindSpaceAddCommGroup (n : ℕ) (k : PosKind) : AddCommGroup (kindSpace n k) := by
  cases k <;> dsimp only [kindSpace] <;> infer_instance

def kindSpaceToFin (n : ℕ) : (k : PosKind) → kindSpace n k ≃+ (Fin (kindDim n k) → ZMod 3)
  | PosKind.out => zmod3ToFin1
  | PosKind.emb => AddEquiv.refl _
  | PosKind.slot7 => AddEquiv.refl _
  | PosKind.scal1 => zmod3ToFin1

noncomputable def fullSpaceEquiv (n : ℕ) :
    (∀ p : Fin 28 × Fin 6, kindSpace n (posKind p)) ≃+ ZMod 3 × (Fin (1000 * (n + 1)) → ZMod 3) := by
  let eSplit : (∀ p : Fin 28 × Fin 6, kindSpace n (posKind p)) ≃+
      ZMod 3 × (∀ p : OtherPos, Fin (otherDim n p) → ZMod 3) :=
    { toFun := fun f => (f posOut, fun p => kindSpaceToFin n (posKind p.1) (f p.1))
      invFun := fun g p =>
        if hp : p = posOut then hp ▸ g.1
        else (kindSpaceToFin n (posKind p)).symm (g.2 ⟨p, hp⟩)
      left_inv := fun f => by
        funext p; by_cases hp : p = posOut
        · subst hp; rfl
        · simp [hp]
      right_inv := fun ⟨x, y⟩ => by
        refine Prod.ext rfl ?_; funext p; dsimp only; simp only [p.2, ↓reduceDIte]
        exact (kindSpaceToFin n (posKind p.1)).apply_symm_apply (y p)
      map_add' := fun f1 f2 => by
        refine Prod.ext rfl ?_; funext p; exact map_add (kindSpaceToFin n (posKind p.1)) (f1 p.1) (f2 p.1) }
  exact eSplit.trans ((AddEquiv.refl (ZMod 3)).prodCongr (otherSpaceEquiv n))

lemma fullSpaceEquiv_fst (n : ℕ) (f : ∀ p : Fin 28 × Fin 6, kindSpace n (posKind p)) :
    (fullSpaceEquiv n f).1 = f posOut := rfl

lemma fullSpaceEquiv_snd (n : ℕ) (f : ∀ p : Fin 28 × Fin 6, kindSpace n (posKind p)) :
    (fullSpaceEquiv n f).2 =
      otherSpaceEquiv n (fun p : OtherPos => kindSpaceToFin n (posKind p.1) (f p.1)) := rfl

def kindSlot (A7 : Alphabet7DSpec) (n : ℕ)
    (prev : TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3)) :
    (k : PosKind) → TwoColorSlot A7.ValidA A7.ValidB (kindSpace n k)
  | PosKind.out => scalarSlot A7.ValidA A7.ValidB
  | PosKind.emb => prev
  | PosKind.slot7 => A7.toSlot
  | PosKind.scal1 => scalarSlot A7.ValidA A7.ValidB

def GluedBlock.mapEquiv {ValidA ValidB : Vec7 → Prop} {V W : Type}
    [AddCommGroup V] [AddCommGroup W] (G : GluedBlock ValidA ValidB V) (e : V ≃+ W) :
    GluedBlock ValidA ValidB W where
  Rec := G.Rec; instFin := G.instFin; instDec := G.instDec
  IdxA := G.IdxA; IdxB := G.IdxB; instFinA := G.instFinA; instFinB := G.instFinB
  realize := fun r a b => e (G.realize r a b)
  recovery := fun r1 r2 r3 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 h => by
    have h0 : e (G.realize r1 a1 b1 + G.realize r2 a2 b2 + G.realize r3 a3 b3) = 0 := by
      simpa [map_add] using h
    exact G.recovery r1 r2 r3 a1 b1 a2 b2 a3 b3 ha1 hb1 ha2 hb2 ha3 hb3 (e.map_eq_zero_iff.mp h0)

def outScalarVal (A7 : Alphabet7DSpec) (n : ℕ)
    (prev : TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3))
    (r : Σ w : AdmittedWalk, ∀ p : Fin 28 × Fin 6,
      (kindSlot A7 n prev (posKind p)).Rec (walkWord w p)) : ZMod 3 :=
  (scalarSlot A7.ValidA A7.ValidB).realize (walkWord r.1 posOut) (r.2 posOut)
    (fun i => Empty.elim i) (fun j => Empty.elim j)

lemma scalarSlot_realize_irrel {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (rc : (scalarSlot ValidA ValidB).Rec c) (a1 a2 b1 b2) :
    (scalarSlot ValidA ValidB).realize c rc a1 b1 =
    (scalarSlot ValidA ValidB).realize c rc a2 b2 := by cases c <;> rfl

lemma equiv_cast_symm_eq {α : Type} {F : α → Type} {x y : α} (h : y = x) (i : F y) :
    (Equiv.cast (congrArg F h.symm)).symm i = h ▸ i := by subst h; rfl

lemma scalarSlot_eq_true_of_zero {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (x : (scalarSlot ValidA ValidB).Rec c)
    (h : (scalarSlot ValidA ValidB).realize c x (fun i => Empty.elim i) (fun j => Empty.elim j) = 0) :
    c = true := by
  cases c with
  | true => rfl
  | false => unfold scalarSlot at h; dsimp only at h; cases x <;> exact absurd h (by decide)

lemma scalarSlot_eq_false_of_one {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (x : (scalarSlot ValidA ValidB).Rec c)
    (h : (scalarSlot ValidA ValidB).realize c x (fun i => Empty.elim i) (fun j => Empty.elim j) = 1) :
    c = false := by
  cases c with
  | false => rfl
  | true => unfold scalarSlot at h; dsimp only at h; exact absurd h (by decide)

lemma scalarSlot_rec_unique {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (x y : (scalarSlot ValidA ValidB).Rec c)
    (h : (scalarSlot ValidA ValidB).realize c x (fun i => Empty.elim i) (fun j => Empty.elim j) =
         (scalarSlot ValidA ValidB).realize c y (fun i => Empty.elim i) (fun j => Empty.elim j)) :
    x = y := by
  cases c with
  | true => cases x; cases y; rfl
  | false => unfold scalarSlot at h; dsimp only at h; cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

lemma scalarSlot_true_pos_one {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (hc : c = false) (a b) :
    (scalarSlot ValidA ValidB).realize c (hc ▸ (true : Bool)) a b = 1 := by subst hc; rfl

lemma scalarSlot_unit_zero {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (hc : c = true) (a b) :
    (scalarSlot ValidA ValidB).realize c (hc ▸ ()) a b = 0 := by subst hc; rfl

lemma scalarSlot_false_neg_one {ValidA ValidB : Vec7 → Prop}
    (c : Bool) (hc : c = false) (a b) :
    (scalarSlot ValidA ValidB).realize c (hc ▸ (false : Bool)) a b = -1 := by subst hc; rfl

noncomputable def levelStep (A7 : Alphabet7DSpec) (n : ℕ)
    (prev : TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3)) :
    TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * (n + 1)) → ZMod 3) := by
  let S := fun p : Fin 28 × Fin 6 => kindSlot A7 n prev (posKind p)
  let G0 : GluedBlock A7.ValidA A7.ValidB (∀ p : Fin 28 × Fin 6, kindSpace n (posKind p)) :=
    slot_glue S walkWord admittedAB28_isSynchronizing
  let G : GluedBlock A7.ValidA A7.ValidB (ZMod 3 × (Fin (1000 * (n + 1)) → ZMod 3)) :=
    G0.mapEquiv (fullSpaceEquiv n)
  let scalVal : G.Rec → ZMod 3 := outScalarVal A7 n prev
  have hscal_eq : ∀ (r : G.Rec) a b, (G.realize r a b).1 = scalVal r := by
    rintro ⟨w, rs⟩ a b
    change (fullSpaceEquiv n (G0.realize ⟨w, rs⟩ a b)).1 = outScalarVal A7 n prev ⟨w, rs⟩
    rw [fullSpaceEquiv_fst]
    exact scalarSlot_realize_irrel (walkWord w posOut) (rs posOut) _ _ _ _
  have hflip : ∀ r : G.Rec, scalVal r = 1 →
      Σ' (r' : G.Rec), scalVal r' = -1 ∧ ∃ (eA : G.IdxA r ≃ G.IdxA r') (eB : G.IdxB r ≃ G.IdxB r'),
        ∀ a b, (G.realize r' (a ∘ eA.symm) (b ∘ eB.symm)).2 = (G.realize r a b).2 := by
    rintro ⟨w, rs⟩ h1
    have hwc : walkWord w posOut = false := by
      cases hc : walkWord w posOut
      · rfl
      · exfalso
        have hz : scalVal ⟨w, rs⟩ = 0 := by
          dsimp only [scalVal, outScalarVal]; generalize rs posOut = x; revert x; rw [hc]; intro x; rfl
        rw [hz] at h1; exact (by decide : (0 : ZMod 3) ≠ 1) h1
    let newOut : (S posOut).Rec (walkWord w posOut) := hwc ▸ (false : Bool)
    let rs' : ∀ p : Fin 28 × Fin 6, (S p).Rec (walkWord w p) :=
      fun p => if hp : p = posOut then hp ▸ newOut else rs p
    refine ⟨⟨w, rs'⟩, ?_, ?_⟩
    · change outScalarVal A7 n prev ⟨w, rs'⟩ = -1
      dsimp only [outScalarVal]; have hpos : rs' posOut = newOut := by simp only [rs', ↓reduceDIte]
      rw [hpos]; exact scalarSlot_false_neg_one (walkWord w posOut) hwc _ _
    · let eA_p : ∀ p : Fin 28 × Fin 6,
          (S p).IdxA (walkWord w p) (rs p) ≃ (S p).IdxA (walkWord w p) (rs' p) := fun p =>
        if hp : p = posOut then hp ▸ (Equiv.refl Empty)
        else Equiv.cast (congrArg ((S p).IdxA (walkWord w p)) (by simp only [rs', hp, ↓reduceDIte]))
      let eB_p : ∀ p : Fin 28 × Fin 6,
          (S p).IdxB (walkWord w p) (rs p) ≃ (S p).IdxB (walkWord w p) (rs' p) := fun p =>
        if hp : p = posOut then hp ▸ (Equiv.refl Empty)
        else Equiv.cast (congrArg ((S p).IdxB (walkWord w p)) (by simp only [rs', hp, ↓reduceDIte]))
      let eA := Equiv.sigmaCongrRight eA_p; let eB := Equiv.sigmaCongrRight eB_p
      refine ⟨eA, eB, fun a b => ?_⟩
      change (fullSpaceEquiv n (G0.realize ⟨w, rs'⟩ (a ∘ eA.symm) (b ∘ eB.symm))).2 =
        (fullSpaceEquiv n (G0.realize ⟨w, rs⟩ a b)).2
      rw [fullSpaceEquiv_snd, fullSpaceEquiv_snd]; congr 1; funext p
      have hp : p.1 ≠ posOut := p.2; congr 1; dsimp only [G0, slot_glue]
      have hrs : rs' p.1 = rs p.1 := by simp only [rs', hp, ↓reduceDIte]
      have heA_symm : ∀ i, eA.symm ⟨p.1, i⟩ = ⟨p.1, hrs ▸ i⟩ := fun i => by
        have hstep : eA_p p.1 = Equiv.cast (congrArg ((S p.1).IdxA (walkWord w p.1)) hrs.symm) := by
          dsimp only [eA_p]; rw [dite_eq_right_of_eq_false (eq_false hp)]
        change (⟨p.1, (eA_p p.1).symm i⟩ : Σ q, (S q).IdxA (walkWord w q) (rs q)) = ⟨p.1, hrs ▸ i⟩
        rw [hstep, equiv_cast_symm_eq]
      have heB_symm : ∀ j, eB.symm ⟨p.1, j⟩ = ⟨p.1, hrs ▸ j⟩ := fun j => by
        have hstep : eB_p p.1 = Equiv.cast (congrArg ((S p.1).IdxB (walkWord w p.1)) hrs.symm) := by
          dsimp only [eB_p]; rw [dite_eq_right_of_eq_false (eq_false hp)]
        change (⟨p.1, (eB_p p.1).symm j⟩ : Σ q, (S q).IdxB (walkWord w q) (rs q)) = ⟨p.1, hrs ▸ j⟩
        rw [hstep, equiv_cast_symm_eq]
      have hreal_eq : ∀ (r1 r2 : (S p.1).Rec (walkWord w p.1)) (h : r1 = r2)
          (fA : (S p.1).IdxA (walkWord w p.1) r1 → Vec7) (fB : (S p.1).IdxB (walkWord w p.1) r1 → Vec7)
          (gA : (S p.1).IdxA (walkWord w p.1) r2 → Vec7) (gB : (S p.1).IdxB (walkWord w p.1) r2 → Vec7),
          (∀ i, fA i = gA (h ▸ i)) → (∀ j, fB j = gB (h ▸ j)) →
          (S p.1).realize (walkWord w p.1) r1 fA fB = (S p.1).realize (walkWord w p.1) r2 gA gB := by
        intro r1 r2 h fA fB gA gB hfA hfB; subst h; congr 1; exact funext hfA; exact funext hfB
      exact hreal_eq (rs' p.1) (rs p.1) hrs _ _ _ _ (fun i => congrArg a (heA_symm i)) (fun j => congrArg b (heB_symm j))
  exact slot_delete_scalar G scalVal hscal_eq hflip

noncomputable def levelSlot (A7 : Alphabet7DSpec) :
    (n : ℕ) → TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3)
  | 0 => depth0Slot A7.ValidA A7.ValidB
  | n + 1 => levelStep A7 n (levelSlot A7 n)

abbrev Mat2R := Bool → Bool → ℝ
def matMul (M N : Mat2R) : Mat2R := fun a c => ∑ b : Bool, M a b * N b c
def matId : Mat2R := fun a b => if a = b then 1 else 0
def matPow (M : Mat2R) : ℕ → Mat2R | 0 => matId | n + 1 => matMul M (matPow M n)

lemma matMul_assoc (A B C : Mat2R) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext a d; unfold matMul; simp only [Fintype.sum_bool]; ring

lemma matPow_succ_right (M : Mat2R) : ∀ n : ℕ, matPow M (n + 1) = matMul (matPow M n) M
  | 0 => by funext a c; change matMul M matId a c = matMul matId M a c; unfold matMul matId; cases a <;> cases c <;> simp
  | n + 1 => by change matMul M (matPow M (n + 1)) = matMul (matMul M (matPow M n)) M; rw [matPow_succ_right M n, matMul_assoc]

def posWeight (X Y : ℝ) (w : AdmittedWalk) (p : Fin 28 × Fin 6) : ℝ :=
  match posKind p with
  | PosKind.out => 1
  | PosKind.emb => 1
  | PosKind.slot7 => if walkWord w p then X else 64 + Y
  | PosKind.scal1 => if walkWord w p then 1 else 2

def walkWeight (X Y : ℝ) (w : AdmittedWalk) : ℝ :=
  ∏ p : Fin 28 × Fin 6, posWeight X Y w p

noncomputable def walksOut (a : Bool) : Finset AdmittedWalk :=
  Finset.univ.filter (fun w : AdmittedWalk => walkOutColor w = a)

noncomputable def walksOutEmb (a b : Bool) : Finset AdmittedWalk :=
  Finset.univ.filter (fun w : AdmittedWalk => walkOutColor w = a ∧ walkEmbColor w = b)

noncomputable def K_exact (X Y : ℝ) : Mat2R := fun a b =>
  ∑ w ∈ walksOutEmb a b, walkWeight X Y w

noncomputable def recWeightSum {ValidA ValidB : Vec7 → Prop} {V : Type} [AddCommGroup V]
    (S : TwoColorSlot ValidA ValidB V) (X Y : ℝ) (c : Bool) : ℝ :=
  letI := S.instFin c
  ∑ r : S.Rec c, X ^ (S.numA c r) * Y ^ (S.numB c r)

lemma recWeightSum_alphabet7D (A7 : Alphabet7DSpec) (X Y : ℝ) (c : Bool) :
    recWeightSum A7.toSlot X Y c = if c then X else 64 + Y := by
  cases c <;> unfold recWeightSum TwoColorSlot.numA TwoColorSlot.numB Alphabet7DSpec.toSlot alphabet7DSlot
  · rw [Fintype.sum_sum_type]; simp
  · simp

lemma recWeightSum_scalar {ValidA ValidB : Vec7 → Prop} (X Y : ℝ) (c : Bool) :
    recWeightSum (scalarSlot ValidA ValidB) X Y c = if c then 1 else 2 := by
  cases c <;> unfold recWeightSum TwoColorSlot.numA TwoColorSlot.numB scalarSlot <;> simp

private def mkOutSlotRec {ValidA ValidB : Vec7 → Prop} (a : Bool) {b : Bool} (h : b = !a) :
    (scalarSlot ValidA ValidB).Rec b :=
  match a with
  | false => h ▸ ()
  | true => h ▸ (true : Bool)

private lemma mkOutSlotRec_realize {ValidA ValidB : Vec7 → Prop} (a : Bool) {b : Bool} (h : b = !a) fA fB :
    (scalarSlot ValidA ValidB).realize b (mkOutSlotRec a h) fA fB = (if a then 1 else 0) := by
  cases a <;> subst h <;> rfl

private lemma wordOfOutScal {ValidA ValidB : Vec7 → Prop} (a : Bool) {b : Bool}
    (x : (scalarSlot ValidA ValidB).Rec b)
    (h : (scalarSlot ValidA ValidB).realize b x (fun i => Empty.elim i) (fun j => Empty.elim j) =
      if a then 1 else 0) : b = !a := by
  cases a
  · exact scalarSlot_eq_true_of_zero b x h
  · exact scalarSlot_eq_false_of_one b x h

private lemma recWeightSum_levelStep_expand (A7 : Alphabet7DSpec) (n : ℕ)
    (prev : TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3))
    (X Y : ℝ) (a : Bool) :
    recWeightSum (levelStep A7 n prev) X Y a =
      ∑ w ∈ walksOut a,
        ∏ p : OtherPos, recWeightSum (kindSlot A7 n prev (posKind p.1)) X Y (walkWord w p.1) := by
  classical
  let S := fun p : Fin 28 × Fin 6 => kindSlot A7 n prev (posKind p)
  let _ : ∀ w : AdmittedWalk, Fintype (∀ p : Fin 28 × Fin 6, (S p).Rec (walkWord w p)) :=
    fun w => @Pi.instFintype _ _ _ _ (fun p => (S p).instFin (walkWord w p))
  let _ : ∀ w : AdmittedWalk, Fintype (∀ p : OtherPos, (S p.1).Rec (walkWord w p.1)) :=
    fun w => @Pi.instFintype _ _ _ _ (fun p => (S p.1).instFin (walkWord w p.1))
  have hprod_expand : ∀ w : AdmittedWalk,
      (∏ p : OtherPos, recWeightSum (S p.1) X Y (walkWord w p.1)) =
      ∑ rs : (∀ p : OtherPos, (S p.1).Rec (walkWord w p.1)),
        X ^ (∑ p : OtherPos, (S p.1).numA (walkWord w p.1) (rs p)) *
        Y ^ (∑ p : OtherPos, (S p.1).numB (walkWord w p.1) (rs p)) := fun w => by
    let _ : ∀ p : OtherPos, Fintype ((S p.1).Rec (walkWord w p.1)) :=
      fun p => (S p.1).instFin (walkWord w p.1)
    unfold recWeightSum; rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun rs _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl fun w _ => hprod_expand w]
  have hsigma :
      (∑ w ∈ walksOut a,
        ∑ rs : (∀ p : OtherPos, (S p.1).Rec (walkWord w p.1)),
          X ^ (∑ p : OtherPos, (S p.1).numA (walkWord w p.1) (rs p)) *
          Y ^ (∑ p : OtherPos, (S p.1).numB (walkWord w p.1) (rs p))) =
      ∑ x ∈ (walksOut a).sigma (fun w : AdmittedWalk =>
          (Finset.univ : Finset (∀ p : OtherPos, (S p.1).Rec (walkWord w p.1)))),
        X ^ (∑ p : OtherPos, (S p.1).numA (walkWord x.1 p.1) (x.2 p)) *
        Y ^ (∑ p : OtherPos, (S p.1).numB (walkWord x.1 p.1) (x.2 p)) :=
    Finset.sum_sigma' (walksOut a) _ _
  rw [hsigma]
  have hsum_erase_other : ∀ (f : Fin 28 × Fin 6 → ℕ), f posOut = 0 →
      (∑ p : Fin 28 × Fin 6, f p) = ∑ p : OtherPos, f p.1 := fun f hf0 => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ posOut), hf0, zero_add]
    refine (Finset.sum_bij (fun p (_ : p ∈ (Finset.univ : Finset OtherPos)) => p.1) ?_ ?_ ?_ ?_).symm
    · intro p _; exact Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩
    · intro p1 _ p2 _ h; exact Subtype.ext h
    · intro q hq; exact ⟨⟨q, (Finset.mem_erase.mp hq).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hwc_iff : ∀ w : AdmittedWalk, walkWord w posOut = !a ↔ walkOutColor w = a := fun w => by
    unfold walkOutColor; cases walkWord w posOut <;> cases a <;> decide
  let _ := (levelStep A7 n prev).instFin a
  change ∑ r : {r : Σ w : AdmittedWalk, ∀ p : Fin 28 × Fin 6, (S p).Rec (walkWord w p) //
        outScalarVal A7 n prev r = if a then 1 else 0},
      X ^ ((levelStep A7 n prev).numA a r) * Y ^ ((levelStep A7 n prev).numB a r) = _
  refine Finset.sum_bij (fun r _ => ⟨r.1.1, fun p => r.1.2 p.1⟩) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_sigma]; unfold walksOut; rw [Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, (hwc_iff r.1.1).1 (wordOfOutScal a (r.1.2 posOut) r.2)⟩, Finset.mem_univ _⟩
  · rintro ⟨⟨w1, rs1⟩, h1r⟩ _ ⟨⟨w2, rs2⟩, h2r⟩ _ heq
    have hw : w1 = w2 := congrArg Sigma.fst heq
    subst hw
    apply Subtype.ext
    exact congrArg (Sigma.mk w1) (funext fun p => by
      by_cases hp : p = posOut
      · subst hp
        exact scalarSlot_rec_unique (walkWord w1 posOut) (rs1 posOut) (rs2 posOut) (h1r.trans h2r.symm)
      · exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) ⟨p, hp⟩)
  · rintro ⟨w, rs⟩ hmem
    rw [Finset.mem_sigma] at hmem; unfold walksOut at hmem; rw [Finset.mem_filter] at hmem
    have hwc : walkWord w posOut = !a := (hwc_iff w).2 hmem.1.2
    let outRec : (S posOut).Rec (walkWord w posOut) := mkOutSlotRec a hwc
    let fullRs : ∀ p : Fin 28 × Fin 6, (S p).Rec (walkWord w p) :=
      fun p => if hp : p = posOut then hp ▸ outRec else rs ⟨p, hp⟩
    refine ⟨⟨⟨w, fullRs⟩, ?_⟩, Finset.mem_univ _, ?_⟩
    · dsimp only [outScalarVal]
      have hpos : fullRs posOut = outRec := by dsimp only [fullRs]; simp only [↓reduceDIte]
      rw [hpos]
      exact mkOutSlotRec_realize a hwc _ _
    · congr 1; funext p; dsimp only [fullRs]; rw [dite_eq_right_of_eq_false (eq_false p.2)]
  · intro r _
    have hA : (levelStep A7 n prev).numA a r =
        ∑ p : OtherPos, (S p.1).numA (walkWord r.1.1 p.1) (r.1.2 p.1) := by
      have hsig : (levelStep A7 n prev).numA a r =
          ∑ p : Fin 28 × Fin 6, (S p).numA (walkWord r.1.1 p) (r.1.2 p) := by
        let _ : ∀ p : Fin 28 × Fin 6, Fintype ((S p).IdxA (walkWord r.1.1 p) (r.1.2 p)) :=
          fun p => (S p).instFinA (walkWord r.1.1 p) (r.1.2 p)
        unfold TwoColorSlot.numA levelStep slot_delete_scalar GluedBlock.mapEquiv slot_glue
        exact Fintype.card_sigma
      rw [hsig]; exact hsum_erase_other _ rfl
    have hB : (levelStep A7 n prev).numB a r =
        ∑ p : OtherPos, (S p.1).numB (walkWord r.1.1 p.1) (r.1.2 p.1) := by
      have hsig : (levelStep A7 n prev).numB a r =
          ∑ p : Fin 28 × Fin 6, (S p).numB (walkWord r.1.1 p) (r.1.2 p) := by
        let _ : ∀ p : Fin 28 × Fin 6, Fintype ((S p).IdxB (walkWord r.1.1 p) (r.1.2 p)) :=
          fun p => (S p).instFinB (walkWord r.1.1 p) (r.1.2 p)
        unfold TwoColorSlot.numB levelStep slot_delete_scalar GluedBlock.mapEquiv slot_glue
        exact Fintype.card_sigma
      rw [hsig]; exact hsum_erase_other _ rfl
    rw [hA, hB]

theorem recWeightSum_levelStep (A7 : Alphabet7DSpec) (n : ℕ)
    (prev : TwoColorSlot A7.ValidA A7.ValidB (Fin (1000 * n) → ZMod 3))
    (X Y : ℝ) (a : Bool) :
    recWeightSum (levelStep A7 n prev) X Y a =
      ∑ b : Bool, K_exact X Y a b * recWeightSum prev X Y b := by
  classical
  let S := fun p : Fin 28 × Fin 6 => kindSlot A7 n prev (posKind p)
  rw [recWeightSum_levelStep_expand A7 n prev X Y a]
  have hterm : ∀ w : AdmittedWalk,
      (∏ p : OtherPos, recWeightSum (S p.1) X Y (walkWord w p.1)) =
      walkWeight X Y w * recWeightSum prev X Y (walkEmbColor w) := fun w => by
    have hEmbMem : (⟨posEmb, by decide⟩ : OtherPos) ∈ (Finset.univ : Finset OtherPos) := Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ hEmbMem]
    have hEmbVal : recWeightSum (S posEmb) X Y (walkWord w posEmb) = recWeightSum prev X Y (walkEmbColor w) := rfl
    rw [hEmbVal, mul_comm]; congr 1; unfold walkWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ posOut)]
    have hOutW : posWeight X Y w posOut = 1 := rfl
    rw [hOutW, one_mul]
    have hEmbIn : posEmb ∈ (Finset.univ : Finset (Fin 28 × Fin 6)).erase posOut := by
      simp [show posEmb ≠ posOut by decide]
    rw [← Finset.mul_prod_erase _ _ hEmbIn]
    have hEmbW : posWeight X Y w posEmb = 1 := rfl
    rw [hEmbW, one_mul]
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp ⊢
      exact ⟨fun he => hp (Subtype.ext he), p.2⟩
    · intro p1 _ p2 _ heq; exact Subtype.ext heq
    · intro q hq; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
      exact ⟨⟨q, hq.2⟩, by simp [Subtype.ext_iff, hq.1], rfl⟩
    · intro p hp; simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
      have hneE : p.1 ≠ posEmb := fun he => hp (Subtype.ext he)
      have hnotOut : posKind p.1 ≠ PosKind.out := by
        unfold posKind; simp only [p.2, ↓reduceIte]; split_ifs <;> decide
      have hnotEmb : posKind p.1 ≠ PosKind.emb := by
        unfold posKind; simp only [p.2, hneE, ↓reduceIte]; split_ifs <;> decide
      dsimp only [S, posWeight]
      cases hk : posKind p.1
      · exact absurd hk hnotOut
      · exact absurd hk hnotEmb
      · exact recWeightSum_alphabet7D A7 X Y (walkWord w p.1)
      · exact recWeightSum_scalar X Y (walkWord w p.1)
  rw [Finset.sum_congr rfl fun w _ => hterm w]; unfold K_exact
  have hsum_mul :
      (∑ b : Bool, (∑ w ∈ walksOutEmb a b, walkWeight X Y w) * recWeightSum prev X Y b) =
      ∑ b : Bool, ∑ w ∈ walksOutEmb a b, walkWeight X Y w * recWeightSum prev X Y (walkEmbColor w) := by
    refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.mp hw).2.2]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset Bool) : Set Bool) (walksOutEmb a) := by
    intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro w h1w h2w
    exact hne ((Finset.mem_filter.mp h1w).2.2.symm.trans (Finset.mem_filter.mp h2w).2.2)
  have hunion : walksOut a = (Finset.univ : Finset Bool).biUnion (walksOutEmb a) := by
    ext w; unfold walksOut walksOutEmb; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨walkEmbColor w, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  rw [hsum_mul, hunion, Finset.sum_biUnion hdisj]

theorem recWeightSum_levelSlot (A7 : Alphabet7DSpec) (X Y : ℝ) :
    ∀ (n : ℕ) (a : Bool), recWeightSum (levelSlot A7 n) X Y a = (matPow (K_exact X Y) n) a false
  | 0, a => by cases a <;> · unfold levelSlot depth0Slot recWeightSum TwoColorSlot.numA TwoColorSlot.numB matPow matId; simp
  | n + 1, a => by rw [levelSlot, recWeightSum_levelStep A7 n _ X Y a]; simp_rw [recWeightSum_levelSlot A7 X Y n]; rfl

lemma matPow_nonneg {M : Mat2R} (hM : ∀ a b, 0 ≤ M a b) : ∀ n a b, 0 ≤ matPow M n a b
  | 0, a, b => by unfold matPow matId; split_ifs <;> norm_num
  | n + 1, a, b => by unfold matPow matMul; exact Finset.sum_nonneg fun c _ => mul_nonneg (hM a c) (matPow_nonneg hM n c b)

lemma matPow_vec_ge {M : Mat2R} (hM : ∀ a b, 0 ≤ M a b) {v : Bool → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ a, lam * v a ≤ ∑ b : Bool, M a b * v b) :
    ∀ n a, lam ^ n * v a ≤ ∑ b : Bool, matPow M n a b * v b
  | 0, a => by unfold matPow matId; simp
  | n + 1, a => by
      have ih := matPow_vec_ge hM hlam hstep n
      calc lam ^ (n + 1) * v a = lam ^ n * (lam * v a) := by ring
        _ ≤ lam ^ n * (∑ c : Bool, M a c * v c) := mul_le_mul_of_nonneg_left (hstep a) (pow_nonneg hlam n)
        _ = ∑ c : Bool, M a c * (lam ^ n * v c) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ c : Bool, M a c * (∑ b : Bool, matPow M n c b * v b) := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ih c) (hM a c)
        _ = ∑ b : Bool, matPow M (n + 1) a b * v b := by
            change ∑ c : Bool, M a c * (∑ b : Bool, matPow M n c b * v b) =
              ∑ b : Bool, (∑ c : Bool, M a c * matPow M n c b) * v b
            simp only [Fintype.sum_bool]; ring

lemma matPow_vec_le {M : Mat2R} (hM : ∀ a b, 0 ≤ M a b) {v : Bool → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ a, ∑ b : Bool, M a b * v b ≤ lam * v a) :
    ∀ n a, ∑ b : Bool, matPow M n a b * v b ≤ lam ^ n * v a
  | 0, a => by unfold matPow matId; simp
  | n + 1, a => by
      have ih := matPow_vec_le hM hlam hstep n
      calc ∑ b : Bool, matPow M (n + 1) a b * v b
          = ∑ c : Bool, M a c * (∑ b : Bool, matPow M n c b * v b) := by
              change ∑ b : Bool, (∑ c : Bool, M a c * matPow M n c b) * v b =
                ∑ c : Bool, M a c * (∑ b : Bool, matPow M n c b * v b)
              simp only [Fintype.sum_bool]; ring
        _ ≤ ∑ c : Bool, M a c * (lam ^ n * v c) := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (ih c) (hM a c)
        _ = lam ^ n * (∑ c : Bool, M a c * v c) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ lam ^ n * (lam * v a) := mul_le_mul_of_nonneg_left (hstep a) (pow_nonneg hlam n)
        _ = lam ^ (n + 1) * v a := by ring

lemma matPow_00_ge {M : Mat2R} (hM : ∀ a b, 0 < M a b) {v : Bool → ℝ} (hv : ∀ a, 0 < v a) {lam : ℝ} (hlam : 0 < lam)
    (hstep : ∀ a, lam * v a ≤ ∑ b : Bool, M a b * v b) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ n : ℕ, 1 ≤ n → c0 * lam ^ n ≤ matPow M n false false := by
  let δ := min (M false false / v false) (M true false / v true)
  have hδ : 0 < δ := lt_min (div_pos (hM false false) (hv false)) (div_pos (hM true false) (hv true))
  have hMle : ∀ b : Bool, δ * v b ≤ M b false := fun b =>
    (le_div_iff₀ (hv b)).mp (by cases b <;> [exact min_le_left _ _; exact min_le_right _ _])
  refine ⟨δ * v false / lam, div_pos (mul_pos hδ (hv false)) hlam, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    rw [matPow_succ_right M m]; unfold matMul
    have h1 : δ * (∑ b : Bool, matPow M m false b * v b) ≤ ∑ b : Bool, matPow M m false b * M b false := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => by
        calc δ * (matPow M m false b * v b) = matPow M m false b * (δ * v b) := by ring
          _ ≤ matPow M m false b * M b false := mul_le_mul_of_nonneg_left (hMle b) (matPow_nonneg (fun a c => (hM a c).le) m false b)
    have h2 := matPow_vec_ge (fun a c => (hM a c).le) hlam.le hstep m false
    have h3 : δ * (lam ^ m * v false) ≤ ∑ b : Bool, matPow M m false b * M b false :=
      le_trans (mul_le_mul_of_nonneg_left h2 hδ.le) h1
    have h4 : δ * v false / lam * lam ^ (m + 1) = δ * (lam ^ m * v false) := by rw [pow_succ]; field_simp [hlam.ne']
    rwa [h4]

lemma matPow_00_le {M : Mat2R} (hM : ∀ a b, 0 ≤ M a b) {v : Bool → ℝ} (hv : ∀ a, 0 < v a) {lam : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ a, ∑ b : Bool, M a b * v b ≤ lam * v a) (n : ℕ) :
    matPow M n false false ≤ lam ^ n := by
  have h1 : matPow M n false false * v false ≤ ∑ b : Bool, matPow M n false b * v b := by
    have hnn : 0 ≤ matPow M n false true * v true := mul_nonneg (matPow_nonneg hM n false true) (hv true).le
    rw [Fintype.sum_bool]; linarith
  exact le_of_mul_le_mul_right (le_trans h1 (matPow_vec_le hM hlam hstep n false)) (hv false)

private lemma K_exact_nonneg {p1 p2 : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) : ∀ a b, 0 ≤ K_exact p1 p2 a b := by
  intro a b; unfold K_exact walkWeight posWeight
  refine Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun p _ => ?_
  cases posKind p <;> dsimp only
  · norm_num
  · norm_num
  · split_ifs <;> positivity
  · split_ifs <;> norm_num

private lemma scaled_pow_ge {X Y t : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht : 1 ≤ t)
    {e1 e2 : ℤ} {A B : ℕ} (hexp : (0 : ℤ) ≤ e1 * A + e2 * B) :
    X ^ A * Y ^ B ≤ (X * t ^ e1) ^ A * (Y * t ^ e2) ^ B := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpow : (1 : ℝ) ≤ t ^ (e1 * A + e2 * B) := one_le_zpow₀ ht hexp
  have hident : (X * t ^ e1) ^ A * (Y * t ^ e2) ^ B = X ^ A * Y ^ B * t ^ (e1 * A + e2 * B) := by
    rw [mul_pow, mul_pow, ← zpow_natCast (t ^ e1), ← zpow_natCast (t ^ e2), ← zpow_mul, ← zpow_mul]
    have hadd : t ^ (e1 * A) * t ^ (e2 * B) = t ^ (e1 * A + e2 * B) := (zpow_add₀ htpos.ne' (e1 * A) (e2 * B)).symm
    calc X ^ A * t ^ (e1 * A) * (Y ^ B * t ^ (e2 * B)) = X ^ A * Y ^ B * (t ^ (e1 * A) * t ^ (e2 * B)) := by ring
      _ = X ^ A * Y ^ B * t ^ (e1 * A + e2 * B) := by rw [hadd]
  rw [hident]
  calc X ^ A * Y ^ B = X ^ A * Y ^ B * 1 := (mul_one _).symm
    _ ≤ X ^ A * Y ^ B * t ^ (e1 * A + e2 * B) := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem spectral_lower_bound_AB28
    (A7 : Alphabet7DSpec) {X Y t target c_fill : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (ht : 1 < t) (htarget : 0 < target) (hc_fill : 0 < c_fill)
    (hfill : ∀ A B : ℕ, 9 * B ≤ 718 * A → 6 * A ≤ 137 * B →
      ∃ C : Finset ((Fin A → Vec7) × (Fin B → Vec7)),
        IsValidOpenCap A7.ValidA A7.ValidB A B C ∧ c_fill * X ^ A * Y ^ B ≤ (C.card : ℝ))
    {v0 vm vp : Bool → ℝ} (hv0 : ∀ a, 0 < v0 a) (hvm : ∀ a, 0 < vm a) (hvp : ∀ a, 0 < vp a)
    {lam0 lamm lamp : ℝ} (hlam0 : 0 < lam0) (hlamm : 0 ≤ lamm) (hlamp : 0 ≤ lamp)
    (hlamm_lt : lamm < lam0) (hlamp_lt : lamp < lam0) (htarget_pow : target ^ 1000 ≤ lam0)
    (hK0_pos : ∀ a b, 0 < K_exact X Y a b)
    (hK0_vec : ∀ a, lam0 * v0 a ≤ ∑ b : Bool, K_exact X Y a b * v0 b)
    (hKm_vec : ∀ a, ∑ b : Bool, K_exact (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ)) a b * vm b ≤ lamm * vm a)
    (hKp_vec : ∀ a, ∑ b : Bool, K_exact (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ)) a b * vp b ≤ lamp * vp a) :
    target ≤ capSetConstant := by
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have hKm_nn := K_exact_nonneg (p1 := X * t ^ (-718 : ℤ)) (p2 := Y * t ^ (9 : ℤ)) (by positivity) (by positivity)
  have hKp_nn := K_exact_nonneg (p1 := X * t ^ (6 : ℤ)) (p2 := Y * t ^ (-137 : ℤ)) (by positivity) (by positivity)
  rcases matPow_00_ge hK0_pos hv0 hlam0 hK0_vec with ⟨c0, hc0, hK0_low⟩
  have hKm_up : ∀ n, matPow (K_exact (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ))) n false false ≤ lamm ^ n :=
    matPow_00_le hKm_nn hvm hlamm hKm_vec
  have hKp_up : ∀ n, matPow (K_exact (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ))) n false false ≤ lamp ^ n :=
    matPow_00_le hKp_nn hvp hlamp hKp_vec
  have hcap_n : ∀ n : ℕ,
      c_fill * (matPow (K_exact X Y) n false false -
        matPow (K_exact (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ))) n false false -
        matPow (K_exact (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ))) n false false) ≤
      (maxCapSet (1000 * n) : ℝ) := fun n => by
    let Sn := levelSlot A7 n
    let _ := Sn.instFin false; let _ := Sn.instDec false
    let Rcone : Finset (Sn.Rec false) :=
      Finset.univ.filter (fun r => 9 * Sn.numB false r ≤ 718 * Sn.numA false r ∧ 6 * Sn.numA false r ≤ 137 * Sn.numB false r)
    have hfillR : ∀ r ∈ Rcone,
        ∃ C : Finset ((Fin (Sn.numA false r) → Vec7) × (Fin (Sn.numB false r) → Vec7)),
          IsValidOpenCap A7.ValidA A7.ValidB (Sn.numA false r) (Sn.numB false r) C ∧
          c_fill * X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) ≤ (C.card : ℝ) := fun r hr => by
      simp only [Rcone, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hfill (Sn.numA false r) (Sn.numB false r) hr.1 hr.2
    let sb : Sn.Rec false → ℕ := fun r => if hr : r ∈ Rcone then (hfillR r hr).choose.card else 0
    have hfill_nat : ∀ r ∈ Rcone,
        ∃ C : Finset ((Fin (Sn.numA false r) → Vec7) × (Fin (Sn.numB false r) → Vec7)),
          IsValidOpenCap A7.ValidA A7.ValidB (Sn.numA false r) (Sn.numB false r) C ∧ sb r ≤ C.card := fun r hr =>
      ⟨(hfillR r hr).choose, (hfillR r hr).choose_spec.1, by simp [sb, hr]⟩
    rcases Sn.exists_capSet_of_filling Rcone sb hfill_nat with ⟨T, hTcap, hTcard⟩
    have hTmax : (T.card : ℝ) ≤ (maxCapSet (1000 * n) : ℝ) := by exact_mod_cast card_le_maxCapSet hTcap
    have hsb_ge : ∑ r ∈ Rcone, c_fill * X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) ≤ (∑ r ∈ Rcone, sb r : ℕ) := by
      rw [Nat.cast_sum]; refine Finset.sum_le_sum fun r hr => ?_
      simp only [sb, hr, ↓reduceDIte]; exact (hfillR r hr).choose_spec.2
    have hcone_diff :
        recWeightSum Sn X Y false -
          recWeightSum Sn (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ)) false -
          recWeightSum Sn (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ)) false ≤
        ∑ r ∈ Rcone, X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) := by
      unfold recWeightSum
      have hsub : ∑ r : Sn.Rec false, X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) -
          ∑ r ∈ Rcone, X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) =
          ∑ r ∈ Finset.univ \ Rcone, X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) := by
        have hsd := Finset.sum_sdiff (s₁ := Rcone) (s₂ := Finset.univ)
          (f := fun r : Sn.Rec false => X ^ (Sn.numA false r) * Y ^ (Sn.numB false r)) (Finset.subset_univ Rcone)
        linarith
      have hout : ∑ r ∈ Finset.univ \ Rcone, X ^ (Sn.numA false r) * Y ^ (Sn.numB false r) ≤
          ∑ r : Sn.Rec false, (X * t ^ (-718 : ℤ)) ^ (Sn.numA false r) * (Y * t ^ (9 : ℤ)) ^ (Sn.numB false r) +
          ∑ r : Sn.Rec false, (X * t ^ (6 : ℤ)) ^ (Sn.numA false r) * (Y * t ^ (-137 : ℤ)) ^ (Sn.numB false r) := by
        rw [← Finset.sum_add_distrib]
        refine le_trans (Finset.sum_le_sum fun r hr => ?_)
          (Finset.sum_le_univ_sum_of_nonneg fun r => by positivity)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Rcone, Finset.mem_filter, not_and_or, not_le] at hr
        set A := Sn.numA false r; set B := Sn.numB false r
        have hpos1 : 0 ≤ (X * t ^ (-718 : ℤ)) ^ A * (Y * t ^ (9 : ℤ)) ^ B := by positivity
        have hpos2 : 0 ≤ (X * t ^ (6 : ℤ)) ^ A * (Y * t ^ (-137 : ℤ)) ^ B := by positivity
        rcases hr with hbad1 | hbad2
        · have hle1 := scaled_pow_ge hX.le hY.le ht.le (e1 := -718) (e2 := 9) (A := A) (B := B) (by omega)
          linarith
        · have hle2 := scaled_pow_ge hX.le hY.le ht.le (e1 := 6) (e2 := -137) (A := A) (B := B) (by omega)
          linarith
      linarith
    rw [recWeightSum_levelSlot A7 X Y n false,
        recWeightSum_levelSlot A7 (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ)) n false,
        recWeightSum_levelSlot A7 (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ)) n false] at hcone_diff
    have hmul := mul_le_mul_of_nonneg_left hcone_diff hc_fill.le; rw [Finset.mul_sum] at hmul
    have hmul' : ∑ r ∈ Rcone, c_fill * (X ^ Sn.numA false r * Y ^ Sn.numB false r) =
        ∑ r ∈ Rcone, c_fill * X ^ Sn.numA false r * Y ^ Sn.numB false r := Finset.sum_congr rfl fun _ _ => by ring
    rw [hmul'] at hmul
    exact le_trans (le_trans hmul hsb_ge) (le_trans (by exact_mod_cast hTcard) hTmax)
  have hev_m : ∀ᶠ n : ℕ in Filter.atTop, (lamm / lam0) ^ n ≤ c0 / 4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlamm hlam0.le) ((div_lt_one hlam0).mpr hlamm_lt)).eventually
      (ge_mem_nhds (by positivity))
  have hev_p : ∀ᶠ n : ℕ in Filter.atTop, (lamp / lam0) ^ n ≤ c0 / 4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlamp hlam0.le) ((div_lt_one hlam0).mpr hlamp_lt)).eventually
      (ge_mem_nhds (by positivity))
  apply le_capSetConstant_of_subseq (D := 1000) (by omega) (c := c_fill * (c0 / 2)) (by positivity)
  filter_upwards [hev_m, hev_p, Filter.eventually_ge_atTop 1] with n hmn hpn hn1
  have hlam_pos : 0 < lam0 ^ n := pow_pos hlam0 n
  have hm_bd : lamm ^ n ≤ (c0 / 4) * lam0 ^ n := by rw [div_pow] at hmn; exact (div_le_iff₀ hlam_pos).mp hmn
  have hp_bd : lamp ^ n ≤ (c0 / 4) * lam0 ^ n := by rw [div_pow] at hpn; exact (div_le_iff₀ hlam_pos).mp hpn
  have hdiff : (c0 / 2) * lam0 ^ n ≤
      matPow (K_exact X Y) n false false -
        matPow (K_exact (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ))) n false false -
        matPow (K_exact (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ))) n false false := by
    have h0 := hK0_low n hn1; have hm := hKm_up n; have hp := hKp_up n; linarith
  have hpow : target ^ (1000 * n) ≤ lam0 ^ n := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg htarget.le 1000) htarget_pow n
  calc c_fill * (c0 / 2) * target ^ (1000 * n) ≤ c_fill * (c0 / 2) * lam0 ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = c_fill * ((c0 / 2) * lam0 ^ n) := by ring
    _ ≤ c_fill * (matPow (K_exact X Y) n false false -
          matPow (K_exact (X * t ^ (-718 : ℤ)) (Y * t ^ (9 : ℤ))) n false false -
          matPow (K_exact (X * t ^ (6 : ℤ)) (Y * t ^ (-137 : ℤ))) n false false) := mul_le_mul_of_nonneg_left hdiff hc_fill.le
    _ ≤ (maxCapSet (1000 * n) : ℝ) := hcap_n n

end

end C4aCapSet
