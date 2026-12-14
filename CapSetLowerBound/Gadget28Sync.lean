module

public import CapSetLowerBound.CapBasicsAndSlots

/-!
# 28-Step `A¹³ B¹³` Closed-Walk Synchronizing Gadget

Defines the 27-row 8-bit gadget matrix, verifies triple witness/port/potential constraints
via a single kernel-reduced boolean check (`decide +kernel`), and proves that `AdmittedWalk`
forms a synchronizing family on `Fin 28 × Fin 6`.
-/

@[expose] public section

namespace C4aCapSet

section

def gadgetRows : Array Nat :=
  #[209, 57, 85, 177, 29, 109, 205, 229, 233, 173, 99, 139, 39, 120,
    75, 135, 180, 216, 116, 236, 226, 18, 156, 198, 170, 46, 78]

private lemma gadgetRows_size : gadgetRows.size = 27 := rfl

def rowVal (i : Fin 27) : Nat := gadgetRows[i.1]'(by rw [gadgetRows_size]; exact i.2)
def blockingIdx : Fin 27 := ⟨19, by omega⟩
def getBit (r d : Nat) : Nat := (r >>> d) &&& 1
def sigScal (r : Nat) : Nat := 1 - getBit r 4
def realMask : Nat := 252

def realBitPos (j : Fin 6) : Nat :=
  match j.1 with | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 7 | _ => 4

def isLayoutB (t : Fin 28) : Bool := decide (14 ≤ t.1)
def srcPort (isB : Bool) (r : Nat) : Nat := if isB then getBit r 1 else getBit r 0
def tgtPort (isB : Bool) (r : Nat) : Nat := if isB then 1 - getBit r 0 else 1 - getBit r 1

def twoOnes (a b c : Nat) : Nat :=
  ((a &&& b) &&& (255 ^^^ c)) ||| ((a &&& c) &&& (255 ^^^ b)) ||| ((b &&& c) &&& (255 ^^^ a))

def inT1 (isB : Bool) (a b c : Nat) : Bool :=
  (twoOnes a b c &&& realMask) == 0 &&
  srcPort isB a + srcPort isB b + srcPort isB c == 1 &&
  tgtPort isB a + tgtPort isB b + tgtPort isB c == 1

def inT2 (isB : Bool) (a b c : Nat) : Bool :=
  (twoOnes a b c &&& realMask) == 0 &&
  srcPort isB a + srcPort isB b + srcPort isB c == 2 &&
  tgtPort isB a + tgtPort isB b + tgtPort isB c == 2

/-- Six classes of nonblocking rows, in lexicographic order of the two A ports
and then by increasing number of marked 7-dimensional positions. Row 236 is
ignored by the window bounds. -/
def classScore (r : Nat) (a b c d e f : Int) : Int :=
  let s := srcPort false r
  let t := tgtPort false r
  let h := sigScal r
  if s == 0 then
    if t == 0 then (if h == 0 then a else b) else c
  else if t == 0 then d else (if h == 0 then e else f)

def s1Step (isB : Bool) (r : Nat) : Int :=
  if isB then classScore r 0 6 3 3 0 (-6)
  else classScore r (-8) (-8) 6 2 16 16

def s2Step (isB : Bool) (r : Nat) : Int :=
  if isB then classScore r 8 8 (-4) (-4) (-16) (-16)
  else classScore r 0 (-6) (-7) 1 0 6

def lHeadA (r : Nat) : Int := classScore r 2 2 (-4) 3 (-3) (-3)
def uHeadA (r : Nat) : Int := classScore r (-13) (-8) (-1) (-1) 6 1

def checkAllTriples : Bool :=
  (List.range 27).all fun i =>
    let ra := gadgetRows[i]!
    (List.range 27).all fun j =>
      let rb := gadgetRows[j]!
      (List.range 27).all fun k =>
        let rc := gadgetRows[k]!
        let hNoReal :=
          if (twoOnes ra rb rc &&& realMask) == 0 && !(i == j && j == k) then
            (srcPort false ra + srcPort false rb + srcPort false rc == 2 ||
             tgtPort false ra + tgtPort false rb + tgtPort false rc == 1) &&
            (srcPort true ra + srcPort true rb + srcPort true rc == 2 ||
             tgtPort true ra + tgtPort true rb + tgtPort true rc == 1)
          else true
        let hT1A := if inT1 false ra rb rc then
          i != 19 && j != 19 && k != 19 &&
          decide (s1Step false ra + s1Step false rb + s1Step false rc ≤ 0) &&
          decide (lHeadA ra + lHeadA rb + lHeadA rc ≥ 1) else true
        let hT1B := if inT1 true ra rb rc then
          i != 19 && j != 19 && k != 19 &&
          decide (s1Step true ra + s1Step true rb + s1Step true rc ≤ 0) else true
        let hT2A := if inT2 false ra rb rc then
          i != 19 && j != 19 && k != 19 &&
          decide (s2Step false ra + s2Step false rb + s2Step false rc ≥ 0) &&
          decide (uHeadA ra + uHeadA rb + uHeadA rc ≤ -1) else true
        let hT2B := if inT2 true ra rb rc then
          i != 19 && j != 19 && k != 19 &&
          decide (s2Step true ra + s2Step true rb + s2Step true rc ≥ 0) else true
        hNoReal && hT1A && hT1B && hT2A && hT2B

private theorem checkAllTriples_ok : checkAllTriples = true := by decide +kernel

lemma gadget_triple_props (i j k : Fin 27) :
    let ra := rowVal i; let rb := rowVal j; let rc := rowVal k
    (((twoOnes ra rb rc &&& realMask) == 0 && !(i.1 == j.1 && j.1 == k.1)) →
      ∀ isB : Bool,
        srcPort isB ra + srcPort isB rb + srcPort isB rc = 2 ∨
        tgtPort isB ra + tgtPort isB rb + tgtPort isB rc = 1) ∧
    (∀ isB : Bool, inT1 isB ra rb rc = true →
      i ≠ blockingIdx ∧ j ≠ blockingIdx ∧ k ≠ blockingIdx ∧
      s1Step isB ra + s1Step isB rb + s1Step isB rc ≤ 0) ∧
    (inT1 false ra rb rc = true → lHeadA ra + lHeadA rb + lHeadA rc ≥ 1) ∧
    (∀ isB : Bool, inT2 isB ra rb rc = true →
      i ≠ blockingIdx ∧ j ≠ blockingIdx ∧ k ≠ blockingIdx ∧
      s2Step isB ra + s2Step isB rb + s2Step isB rc ≥ 0) ∧
    (inT2 false ra rb rc = true → uHeadA ra + uHeadA rb + uHeadA rc ≤ -1) := by
  have hchk := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 checkAllTriples_ok i.1
    (List.mem_range.2 i.2)) j.1 (List.mem_range.2 j.2)) k.1 (List.mem_range.2 k.2)
  have hra : gadgetRows[i.1]! = rowVal i := getElem!_pos gadgetRows i.1 (by rw [gadgetRows_size]; exact i.2)
  have hrb : gadgetRows[j.1]! = rowVal j := getElem!_pos gadgetRows j.1 (by rw [gadgetRows_size]; exact j.2)
  have hrc : gadgetRows[k.1]! = rowVal k := getElem!_pos gadgetRows k.1 (by rw [gadgetRows_size]; exact k.2)
  dsimp only at hchk; simp only [hra, hrb, hrc] at hchk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hnr, ht1a⟩, ht1b⟩, ht2a⟩, ht2b⟩
  have hne : ∀ {x : Fin 27}, (x.1 != 19) = true → x ≠ blockingIdx := fun hx he =>
    (bne_iff_ne.1 hx) (congrArg Fin.val he)
  refine ⟨fun hc isB => ?_, fun isB ht => ?_, fun ht => ?_, fun isB ht => ?_, fun ht => ?_⟩
  · simp only [hc, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnr
    cases isB <;> [exact hnr.1; exact hnr.2]
  · cases isB
    · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht1a
      exact ⟨hne ht1a.1.1.1.1, hne ht1a.1.1.1.2, hne ht1a.1.1.2, ht1a.1.2⟩
    · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht1b
      exact ⟨hne ht1b.1.1.1, hne ht1b.1.1.2, hne ht1b.1.2, ht1b.2⟩
  · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht1a; exact ht1a.2
  · cases isB
    · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht2a
      exact ⟨hne ht2a.1.1.1.1, hne ht2a.1.1.1.2, hne ht2a.1.1.2, ht2a.1.2⟩
    · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht2b
      exact ⟨hne ht2b.1.1.1, hne ht2b.1.1.2, hne ht2b.1.2, ht2b.2⟩
  · simp only [ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at ht2a; exact ht2a.2

private lemma getBit_eq_one_iff_testBit (r d : Nat) : (getBit r d == 1) = r.testBit d := by
  unfold getBit; rw [Nat.testBit, Nat.and_one_is_mod]
  have : (r >>> d) % 2 = 0 ∨ (r >>> d) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma noRealTTO_implies_twoOnes_zero (i j k : Fin 27)
    (hno : ∀ p : Fin 6, let ba := getBit (rowVal i) (realBitPos p) == 1
      let bb := getBit (rowVal j) (realBitPos p) == 1; let bc := getBit (rowVal k) (realBitPos p) == 1
      ¬(ba = true ∧ bb = true ∧ bc = false) ∧ ¬(ba = true ∧ bb = false ∧ bc = true) ∧
      ¬(ba = false ∧ bb = true ∧ bc = true)) :
    (twoOnes (rowVal i) (rowVal j) (rowVal k) &&& realMask) == 0 := by
  rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro d
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hd8 : d < 8
  · have h255 : (255 : Nat).testBit d = true := by
      match d, hd8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide | _ + 8, h => omega
    have htwo : ∀ p : Fin 6, d = realBitPos p → (twoOnes (rowVal i) (rowVal j) (rowVal k)).testBit d = false := by
      intro p hdp; subst hdp; have hnp := hno p; simp only [getBit_eq_one_iff_testBit] at hnp
      unfold twoOnes; simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h255, Bool.true_xor]
      revert hnp
      cases (rowVal i).testBit (realBitPos p) <;> cases (rowVal j).testBit (realBitPos p) <;>
        cases (rowVal k).testBit (realBitPos p) <;> simp
    match d, hd8 with
    | 0, _ => rw [show realMask.testBit 0 = false by decide, Bool.and_false]
    | 1, _ => rw [show realMask.testBit 1 = false by decide, Bool.and_false]
    | 2, _ => rw [htwo ⟨0, by omega⟩ rfl]; rfl
    | 3, _ => rw [htwo ⟨1, by omega⟩ rfl]; rfl
    | 4, _ => rw [htwo ⟨5, by omega⟩ rfl]; rfl
    | 5, _ => rw [htwo ⟨2, by omega⟩ rfl]; rfl
    | 6, _ => rw [htwo ⟨3, by omega⟩ rfl]; rfl
    | 7, _ => rw [htwo ⟨4, by omega⟩ rfl]; rfl
    | _ + 8, h => omega
  · have hm : realMask.testBit d = false := Nat.testBit_lt_two_pow <| by
      have : (256 : Nat) ≤ 2 ^ d := le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
      unfold realMask; omega
    rw [hm, Bool.and_false]

def nextStep (t : Fin 28) : Fin 28 := ⟨(t.1 + 1) % 28, Nat.mod_lt _ (by omega)⟩
def prevStep (t : Fin 28) : Fin 28 := ⟨(t.1 + 27) % 28, Nat.mod_lt _ (by omega)⟩
lemma nextStep_prevStep (t : Fin 28) : nextStep (prevStep t) = t := by ext; dsimp [nextStep, prevStep]; omega

def isClosedWalk (w : Fin 28 → Fin 27) : Prop :=
  ∀ t : Fin 28, tgtPort (isLayoutB t) (rowVal (w t)) = srcPort (isLayoutB (nextStep t)) (rowVal (w (nextStep t)))

def walkSumS1 (w : Fin 28 → Fin 27) : Int := ∑ t : Fin 28, s1Step (isLayoutB t) (rowVal (w t))
def walkSumS2 (w : Fin 28 → Fin 27) : Int := ∑ t : Fin 28, s2Step (isLayoutB t) (rowVal (w t))

def isAdmittedWalk (w : Fin 28 → Fin 27) : Prop :=
  isClosedWalk w ∧ ((∃ t : Fin 28, w t = blockingIdx) ∨
   (walkSumS1 w ≥ lHeadA (rowVal (w ⟨0, by omega⟩)) ∧ walkSumS2 w ≤ uHeadA (rowVal (w ⟨0, by omega⟩))))

abbrev AdmittedWalk := {w : Fin 28 → Fin 27 // isAdmittedWalk w}
def walkWord (w : AdmittedWalk) (p : Fin 28 × Fin 6) : Bool := getBit (rowVal (w.1 p.1)) (realBitPos p.2) == 1

private lemma twoOnes_mask_and_neq (w1 w2 w3 : Fin 28 → Fin 27) (u : Fin 28)
    (hm : (twoOnes (rowVal (w1 u)) (rowVal (w2 u)) (rowVal (w3 u)) &&& realMask) == 0)
    (hneq : ¬(w1 u = w2 u ∧ w2 u = w3 u)) :
    ((twoOnes (rowVal (w1 u)) (rowVal (w2 u)) (rowVal (w3 u)) &&& realMask) == 0 &&
      !((w1 u).1 == (w2 u).1 && (w2 u).1 == (w3 u).1)) = true := by
  rw [Bool.and_eq_true]; refine ⟨hm, ?_⟩
  cases hEq : ((w1 u).1 == (w2 u).1 && (w2 u).1 == (w3 u).1)
  · rfl
  · exfalso; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hEq
    exact hneq ⟨Fin.ext hEq.1, Fin.ext hEq.2⟩

private lemma all_inT1_of_tgtSum_one (w1 w2 w3 : Fin 28 → Fin 27)
    (hc1 : isClosedWalk w1) (hc2 : isClosedWalk w2) (hc3 : isClosedWalk w3)
    (hmask : ∀ t : Fin 28, (twoOnes (rowVal (w1 t)) (rowVal (w2 t)) (rowVal (w3 t)) &&& realMask) == 0)
    (t0 : Fin 28) (ht0 : tgtPort (isLayoutB t0) (rowVal (w1 t0)) +
      tgtPort (isLayoutB t0) (rowVal (w2 t0)) + tgtPort (isLayoutB t0) (rowVal (w3 t0)) = 1) :
    ∀ t : Fin 28, inT1 (isLayoutB t) (rowVal (w1 t)) (rowVal (w2 t)) (rowVal (w3 t)) = true := by
  have hall_tgt : ∀ k : Nat, tgtPort (isLayoutB ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w1 ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩)) +
      tgtPort (isLayoutB ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w2 ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩)) +
      tgtPort (isLayoutB ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w3 ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩)) = 1 := by
    intro k; induction k with
    | zero =>
      have heq : (⟨(t0.1 + 0) % 28, Nat.mod_lt _ (by omega)⟩ : Fin 28) = t0 := Fin.ext (by dsimp; omega)
      rwa [heq]
    | succ k ih =>
      set t : Fin 28 := ⟨(t0.1 + k) % 28, Nat.mod_lt _ (by omega)⟩
      set u := nextStep t
      have heq : u = ⟨(t0.1 + (k + 1)) % 28, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [u, nextStep, t]; omega)
      rw [← heq]
      have hsu : srcPort (isLayoutB u) (rowVal (w1 u)) + srcPort (isLayoutB u) (rowVal (w2 u)) +
          srcPort (isLayoutB u) (rowVal (w3 u)) = 1 := by rw [← hc1 t, ← hc2 t, ← hc3 t]; exact ih
      have hcond := twoOnes_mask_and_neq w1 w2 w3 u (hmask u) (by rintro ⟨h12, h23⟩; rw [h12, h23] at hsu; omega)
      have hor := (gadget_triple_props (w1 u) (w2 u) (w3 u)).1 hcond (isLayoutB u); omega
  have htall : ∀ t : Fin 28, tgtPort (isLayoutB t) (rowVal (w1 t)) +
      tgtPort (isLayoutB t) (rowVal (w2 t)) + tgtPort (isLayoutB t) (rowVal (w3 t)) = 1 := fun t => by
    have hk := hall_tgt ((t.1 + 28 - t0.1) % 28)
    have heq : (⟨(t0.1 + (t.1 + 28 - t0.1) % 28) % 28, Nat.mod_lt _ (by omega)⟩ : Fin 28) = t := Fin.ext (by dsimp; omega)
    rwa [heq] at hk
  intro t; unfold inT1
  have h1 := hc1 (prevStep t); have h2 := hc2 (prevStep t); have h3 := hc3 (prevStep t)
  rw [nextStep_prevStep] at h1 h2 h3
  have hst : srcPort (isLayoutB t) (rowVal (w1 t)) + srcPort (isLayoutB t) (rowVal (w2 t)) +
      srcPort (isLayoutB t) (rowVal (w3 t)) = 1 := by rw [← h1, ← h2, ← h3]; exact htall (prevStep t)
  simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨by simpa [beq_iff_eq] using hmask t, hst⟩, htall t⟩

private lemma all_inT2_of_srcSum_two (w1 w2 w3 : Fin 28 → Fin 27)
    (hc1 : isClosedWalk w1) (hc2 : isClosedWalk w2) (hc3 : isClosedWalk w3)
    (hmask : ∀ t : Fin 28, (twoOnes (rowVal (w1 t)) (rowVal (w2 t)) (rowVal (w3 t)) &&& realMask) == 0)
    (t0 : Fin 28) (ht0 : srcPort (isLayoutB t0) (rowVal (w1 t0)) +
      srcPort (isLayoutB t0) (rowVal (w2 t0)) + srcPort (isLayoutB t0) (rowVal (w3 t0)) = 2) :
    ∀ t : Fin 28, inT2 (isLayoutB t) (rowVal (w1 t)) (rowVal (w2 t)) (rowVal (w3 t)) = true := by
  have hall_src : ∀ k : Nat, srcPort (isLayoutB ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w1 ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩)) +
      srcPort (isLayoutB ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w2 ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩)) +
      srcPort (isLayoutB ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩) (rowVal (w3 ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩)) = 2 := by
    intro k; induction k with
    | zero =>
      have heq : (⟨(t0.1 + 27 * 0) % 28, Nat.mod_lt _ (by omega)⟩ : Fin 28) = t0 := Fin.ext (by dsimp; omega)
      rwa [heq]
    | succ k ih =>
      set t : Fin 28 := ⟨(t0.1 + 27 * k) % 28, Nat.mod_lt _ (by omega)⟩
      set u := prevStep t
      have heq : u = ⟨(t0.1 + 27 * (k + 1)) % 28, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp [u, prevStep, t]; omega)
      rw [← heq]
      have h1 := hc1 u; have h2 := hc2 u; have h3 := hc3 u; rw [nextStep_prevStep] at h1 h2 h3
      have htu : tgtPort (isLayoutB u) (rowVal (w1 u)) + tgtPort (isLayoutB u) (rowVal (w2 u)) +
          tgtPort (isLayoutB u) (rowVal (w3 u)) = 2 := by rw [h1, h2, h3]; exact ih
      have hcond := twoOnes_mask_and_neq w1 w2 w3 u (hmask u) (by rintro ⟨h12, h23⟩; rw [h12, h23] at htu; omega)
      have hor := (gadget_triple_props (w1 u) (w2 u) (w3 u)).1 hcond (isLayoutB u); omega
  have hsall : ∀ t : Fin 28, srcPort (isLayoutB t) (rowVal (w1 t)) +
      srcPort (isLayoutB t) (rowVal (w2 t)) + srcPort (isLayoutB t) (rowVal (w3 t)) = 2 := fun t => by
    have hk := hall_src ((t0.1 + 28 - t.1) % 28)
    have heq : (⟨(t0.1 + 27 * ((t0.1 + 28 - t.1) % 28)) % 28, Nat.mod_lt _ (by omega)⟩ : Fin 28) = t := Fin.ext (by dsimp; omega)
    rwa [heq] at hk
  intro t; unfold inT2
  have hnt : tgtPort (isLayoutB t) (rowVal (w1 t)) + tgtPort (isLayoutB t) (rowVal (w2 t)) +
      tgtPort (isLayoutB t) (rowVal (w3 t)) = 2 := by rw [hc1 t, hc2 t, hc3 t]; exact hsall (nextStep t)
  simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨by simpa [beq_iff_eq] using hmask t, hsall t⟩, hnt⟩

theorem admittedAB28_isSynchronizing : IsSynchronizingFamily AdmittedWalk walkWord := by
  intro w1 w2 w3 hno; by_contra hne
  have hnotall : ∃ t0 : Fin 28, ¬(w1.1 t0 = w2.1 t0 ∧ w2.1 t0 = w3.1 t0) := by
    by_contra hall; push Not at hall
    exact hne ⟨Subtype.ext (funext fun t => (hall t).1), Subtype.ext (funext fun t => (hall t).2)⟩
  have hmask : ∀ t : Fin 28, (twoOnes (rowVal (w1.1 t)) (rowVal (w2.1 t)) (rowVal (w3.1 t)) &&& realMask) == 0 :=
    fun t => noRealTTO_implies_twoOnes_zero _ _ _ fun p => hno (t, p)
  rcases hnotall with ⟨t0, ht0⟩
  rcases (gadget_triple_props (w1.1 t0) (w2.1 t0) (w3.1 t0)).1 (twoOnes_mask_and_neq w1.1 w2.1 w3.1 t0 (hmask t0) ht0) (isLayoutB t0) with hs2 | ht1
  · have hall := all_inT2_of_srcSum_two w1.1 w2.1 w3.1 w1.2.1 w2.2.1 w3.2.1 hmask t0 hs2
    have hnb : ∀ t, w1.1 t ≠ blockingIdx ∧ w2.1 t ≠ blockingIdx ∧ w3.1 t ≠ blockingIdx := fun t =>
      ⟨((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.2.2.1 _ (hall t)).1,
       ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.2.2.1 _ (hall t)).2.1,
       ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.2.2.1 _ (hall t)).2.2.1⟩
    have hw1 := w1.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).1) And.right
    have hw2 := w2.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).2.1) And.right
    have hw3 := w3.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).2.2) And.right
    have hsum : walkSumS2 w1.1 + walkSumS2 w2.1 + walkSumS2 w3.1 ≥ 0 := by
      unfold walkSumS2; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun t _ => ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.2.2.1 _ (hall t)).2.2.2
    have hhead := (gadget_triple_props (w1.1 ⟨0, by omega⟩) (w2.1 ⟨0, by omega⟩) (w3.1 ⟨0, by omega⟩)).2.2.2.2 (by simpa [isLayoutB] using hall ⟨0, by omega⟩)
    omega
  · have hall := all_inT1_of_tgtSum_one w1.1 w2.1 w3.1 w1.2.1 w2.2.1 w3.2.1 hmask t0 ht1
    have hnb : ∀ t, w1.1 t ≠ blockingIdx ∧ w2.1 t ≠ blockingIdx ∧ w3.1 t ≠ blockingIdx := fun t =>
      ⟨((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.1 _ (hall t)).1,
       ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.1 _ (hall t)).2.1,
       ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.1 _ (hall t)).2.2.1⟩
    have hw1 := w1.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).1) And.left
    have hw2 := w2.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).2.1) And.left
    have hw3 := w3.2.2.elim (fun ⟨t, ht⟩ => absurd ht (hnb t).2.2) And.left
    have hsum : walkSumS1 w1.1 + walkSumS1 w2.1 + walkSumS1 w3.1 ≤ 0 := by
      unfold walkSumS1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_nonpos fun t _ => ((gadget_triple_props (w1.1 t) (w2.1 t) (w3.1 t)).2.1 _ (hall t)).2.2.2
    have hhead := (gadget_triple_props (w1.1 ⟨0, by omega⟩) (w2.1 ⟨0, by omega⟩) (w3.1 ⟨0, by omega⟩)).2.2.1 (by simpa [isLayoutB] using hall ⟨0, by omega⟩)
    omega

end

end C4aCapSet
