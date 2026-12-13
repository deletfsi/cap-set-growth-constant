module

public import CapSetLowerBound.CapBasicsAndSlots

/-!
# 7-Dimensional Encoding, GMP Bitmask Bridge, and Leaf Point Masks

Defines the little-endian base-3 bijection between `Vec7` and `Fin 2187`, GMP-safe
bitmask lookup and population predicates, 3-coloring soundness (`maskColor3`),
and the 20 verified leaf point sets Partitioning `U_iso`, `U_act`, and `M`.
-/

@[expose] public section

namespace C4aCapSet

section

def encodeVec7 (v : Vec7) : Fin 2187 :=
  ⟨(v 0).val + 3 * ((v 1).val + 3 * ((v 2).val + 3 * ((v 3).val +
    3 * ((v 4).val + 3 * ((v 5).val + 3 * (v 6).val))))), by
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt; have h4 := (v 4).val_lt; have h5 := (v 5).val_lt
    have h6 := (v 6).val_lt; omega⟩

def decodeVec7 (n : ℕ) : Vec7 := fun j => ((n / 3 ^ j.val) % 3 : ℕ)

def thirdId (a b : ℕ) : ℕ :=
  let d0 := (6 - a % 3 - b % 3) % 3
  let a1 := a / 3; let b1 := b / 3; let d1 := (6 - a1 % 3 - b1 % 3) % 3
  let a2 := a1 / 3; let b2 := b1 / 3; let d2 := (6 - a2 % 3 - b2 % 3) % 3
  let a3 := a2 / 3; let b3 := b2 / 3; let d3 := (6 - a3 % 3 - b3 % 3) % 3
  let a4 := a3 / 3; let b4 := b3 / 3; let d4 := (6 - a4 % 3 - b4 % 3) % 3
  let a5 := a4 / 3; let b5 := b4 / 3; let d5 := (6 - a5 % 3 - b5 % 3) % 3
  let a6 := a5 / 3; let b6 := b5 / 3; let d6 := (6 - a6 % 3 - b6 % 3) % 3
  d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * (d5 + 3 * d6)))))

lemma decodeVec7_val (n : ℕ) (j : Fin 7) : (decodeVec7 n j).val = (n / 3 ^ j.val) % 3 := by
  unfold decodeVec7; rw [ZMod.val_natCast]; exact Nat.mod_mod_of_dvd _ (dvd_refl 3)

lemma decodeVec7_encodeVec7 (v : Vec7) : decodeVec7 (encodeVec7 v).val = v := by
  funext j; apply ZMod.val_injective; rw [decodeVec7_val]
  have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
  have h3 := (v 3).val_lt; have h4 := (v 4).val_lt; have h5 := (v 5).val_lt
  have h6 := (v 6).val_lt; fin_cases j <;> simp [encodeVec7] <;> omega

lemma encodeVec7_decodeVec7 (n : ℕ) (hn : n < 2187) : (encodeVec7 (decodeVec7 n)).val = n := by
  simp only [encodeVec7, decodeVec7_val]
  change n / 1 % 3 + 3 * (n / 3 % 3 + 3 * (n / 9 % 3 + 3 * (n / 27 % 3 +
    3 * (n / 81 % 3 + 3 * (n / 243 % 3 + 3 * (n / 729 % 3)))))) = n; omega

lemma encodeVec7_inj : Function.Injective encodeVec7 := fun u v h => by
  have := congrArg (fun x : Fin 2187 => decodeVec7 x.val) h
  simpa [decodeVec7_encodeVec7] using this

lemma encodeVec7_eq_iff (u v : Vec7) : (encodeVec7 u).val = (encodeVec7 v).val ↔ u = v :=
  ⟨fun h => encodeVec7_inj (Fin.ext h), fun h => by subst h; rfl⟩

lemma thirdId_comm (a b : ℕ) : thirdId a b = thirdId b a := by
  unfold thirdId; have hc : ∀ x y : ℕ, 6 - x % 3 - y % 3 = 6 - y % 3 - x % 3 := fun x y => by omega
  simp only [hc]

private lemma zmod3_zero_sum_val (x y z : ZMod 3) : x + y + z = 0 ↔ z.val = (6 - x.val - y.val) % 3 := by
  have hx := x.val_lt; have hy := y.val_lt; have hz := z.val_lt
  constructor
  · intro h; have hv : (x + y + z).val = 0 := by rw [h]; rfl
    rw [ZMod.val_add, ZMod.val_add] at hv; omega
  · intro hzval; apply ZMod.val_injective; rw [ZMod.val_add, ZMod.val_add]
    change ((x.val + y.val) % 3 + z.val) % 3 = 0; omega

private lemma base3_eq_iff {a b x y : ℕ} (ha : a < 3) (hb : b < 3) :
    a + 3 * x = b + 3 * y ↔ a = b ∧ x = y := by omega
private lemma base3_div3 {a x : ℕ} (ha : a < 3) : (a + 3 * x) / 3 = x := by omega
private lemma base3_mod3 {a x : ℕ} (ha : a < 3) : (a + 3 * x) % 3 = a := by omega

lemma zero_sum_iff_thirdId (u v w : Vec7) :
    u + v + w = 0 ↔ (encodeVec7 w).val = thirdId (encodeVec7 u).val (encodeVec7 v).val := by
  have hu0 := (u 0).val_lt; have hu1 := (u 1).val_lt; have hu2 := (u 2).val_lt
  have hu3 := (u 3).val_lt; have hu4 := (u 4).val_lt; have hu5 := (u 5).val_lt; have hu6 := (u 6).val_lt
  have hv0 := (v 0).val_lt; have hv1 := (v 1).val_lt; have hv2 := (v 2).val_lt
  have hv3 := (v 3).val_lt; have hv4 := (v 4).val_lt; have hv5 := (v 5).val_lt; have hv6 := (v 6).val_lt
  have hw0 := (w 0).val_lt; have hw1 := (w 1).val_lt; have hw2 := (w 2).val_lt
  have hw3 := (w 3).val_lt; have hw4 := (w 4).val_lt; have hw5 := (w 5).val_lt; have hw6 := (w 6).val_lt
  have hcoord : u + v + w = 0 ↔
      (w 0).val = (6 - (u 0).val - (v 0).val) % 3 ∧ (w 1).val = (6 - (u 1).val - (v 1).val) % 3 ∧
      (w 2).val = (6 - (u 2).val - (v 2).val) % 3 ∧ (w 3).val = (6 - (u 3).val - (v 3).val) % 3 ∧
      (w 4).val = (6 - (u 4).val - (v 4).val) % 3 ∧ (w 5).val = (6 - (u 5).val - (v 5).val) % 3 ∧
      (w 6).val = (6 - (u 6).val - (v 6).val) % 3 := by
    constructor
    · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · rw [← zmod3_zero_sum_val]; exact congrFun h _
    · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩; funext j; fin_cases j <;>
        exact (zmod3_zero_sum_val _ _ _).2 (by assumption)
  rw [hcoord]
  simp only [encodeVec7, thirdId, base3_div3 hu0, base3_div3 hu1, base3_div3 hu2, base3_div3 hu3,
    base3_div3 hu4, base3_div3 hu5, base3_div3 hv0, base3_div3 hv1, base3_div3 hv2, base3_div3 hv3,
    base3_div3 hv4, base3_div3 hv5, base3_mod3 hu0, base3_mod3 hu1, base3_mod3 hu2, base3_mod3 hu3,
    base3_mod3 hu4, base3_mod3 hu5, base3_mod3 hv0, base3_mod3 hv1, base3_mod3 hv2, base3_mod3 hv3,
    base3_mod3 hv4, base3_mod3 hv5, Nat.mod_eq_of_lt hu6, Nat.mod_eq_of_lt hv6]
  have hm : ∀ x : ℕ, x % 3 < 3 := fun x => Nat.mod_lt x (by omega)
  rw [base3_eq_iff hw0 (hm _), base3_eq_iff hw1 (hm _), base3_eq_iff hw2 (hm _),
    base3_eq_iff hw3 (hm _), base3_eq_iff hw4 (hm _), base3_eq_iff hw5 (hm _)]

def pow2 (n : ℕ) : ℕ := (2 ^ 243) ^ (n / 243) * 2 ^ (n % 243)
lemma pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by unfold pow2; rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
def bitAt (m n : ℕ) : Bool := (m / pow2 n) % 2 == 1

def listPowSum : List ℕ → ℕ | [] => 0 | x :: xs => pow2 x + listPowSum xs
def isStrictSorted : List ℕ → Bool
  | [] => true | [_] => true | x :: y :: rest => decide (x < y) && isStrictSorted (y :: rest)

lemma isStrictSorted_cons_lt {x : ℕ} {xs : List ℕ} (h : isStrictSorted (x :: xs) = true) :
    (∀ y ∈ xs, x < y) ∧ isStrictSorted xs = true := by
  induction xs generalizing x with
  | nil => simp [isStrictSorted]
  | cons y ys ih =>
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hylt, _⟩ := ih h.2
    refine ⟨fun z hz => ?_, h.2⟩
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 (hylt z hz')

lemma isStrictSorted_nodup {l : List ℕ} (h : isStrictSorted l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hlt, hxs⟩ := isStrictSorted_cons_lt h
    exact List.nodup_cons.2 ⟨fun hx => Nat.lt_irrefl x (hlt x hx), ih hxs⟩

lemma bitAt_eq_testBit (m n : ℕ) : bitAt m n = m.testBit n := by
  unfold bitAt; rw [pow2_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (m / 2 ^ n) % 2 == 1
  · simp only [beq_eq_false_iff_ne] at h; simp [h]
  · simp only [beq_iff_eq] at h; simp [h]

private lemma dvd_listPowSum_of_gt {k : ℕ} {l : List ℕ} (h : ∀ y ∈ l, k < y) : 2 ^ (k + 1) ∣ listPowSum l := by
  induction l with
  | nil => exact dvd_zero _
  | cons y ys ih => simp only [listPowSum, pow2_eq]; exact dvd_add (Nat.pow_dvd_pow 2 (h y (List.mem_cons_self ..))) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

lemma bitAt_listPowSum {l : List ℕ} (hs : isStrictSorted l = true) (n : ℕ) :
    bitAt (listPowSum l) n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [listPowSum, bitAt, pow2_eq]
  | cons x xs ih =>
    have ⟨hlt, hxs⟩ := isStrictSorted_cons_lt hs
    rcases dvd_listPowSum_of_gt hlt with ⟨q, hq⟩
    simp only [listPowSum, pow2_eq, List.mem_cons]; rw [hq]
    by_cases hnx : n = x
    · subst hnx
      have hcalc : (2 ^ n + 2 ^ (n + 1) * q) / 2 ^ n = 1 + 2 * q := by
        rw [show 2 ^ n + 2 ^ (n + 1) * q = 2 ^ n * (1 + 2 * q) from by rw [Nat.pow_succ]; ring, Nat.mul_div_right _ (Nat.two_pow_pos n)]
      simp [bitAt, pow2_eq, hcalc]
    · by_cases hlt_nx : n < x
      · have hne : n ∉ xs := fun hn => Nat.lt_irrefl n (lt_trans hlt_nx (hlt n hn))
        have hd : 2 ^ (n + 1) ∣ 2 ^ x + 2 ^ (x + 1) * q :=
          dvd_add (Nat.pow_dvd_pow 2 (by omega)) (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) q)
        rcases hd with ⟨r, hr⟩
        have hcalc : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ n = 2 * r := by
          rw [hr, Nat.pow_succ, mul_assoc, Nat.mul_div_right _ (Nat.two_pow_pos n)]
        simp [bitAt, pow2_eq, hcalc, hnx, hne]
      · have hstep : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ n = (2 ^ (x + 1) * q) / 2 ^ n := by
          rcases (⟨n - (x + 1), by omega⟩ : ∃ k, n = (x + 1) + k) with ⟨k, rfl⟩
          rw [Nat.pow_add 2 (x + 1) k, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (x + 1)),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), zero_add,
            Nat.mul_div_right q (Nat.two_pow_pos (x + 1))]
        have hbit : bitAt (2 ^ x + 2 ^ (x + 1) * q) n = bitAt (listPowSum xs) n := by
          unfold bitAt; rw [pow2_eq, hstep, hq]
        rw [hbit, ih hxs]; simp [hnx]

lemma testBit_add_of_disj :
    ∀ n m1 m2 : ℕ, (∀ k, m1.testBit k = true → m2.testBit k = false) →
      (m1 + m2).testBit n = (m1.testBit n || m2.testBit n)
  | 0, m1, m2, hdisj => by
    have h0m : ¬(m1 % 2 = 1 ∧ m2 % 2 = 1) := by rintro ⟨h1, h2⟩; have h0 := hdisj 0; simp [Nat.testBit_zero, h1, h2] at h0
    simp only [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m1 with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one m2 with h2 | h2
    · simp [h1, h2, show (m1 + m2) % 2 = 0 by omega]
    · simp [h1, h2, show (m1 + m2) % 2 = 1 by omega]
    · simp [h1, h2, show (m1 + m2) % 2 = 1 by omega]
    · exact absurd ⟨h1, h2⟩ h0m
  | n + 1, m1, m2, hdisj => by
    have h0m : ¬(m1 % 2 = 1 ∧ m2 % 2 = 1) := by rintro ⟨h1, h2⟩; have h0 := hdisj 0; simp [Nat.testBit_zero, h1, h2] at h0
    have hrec : ∀ k, (m1 / 2).testBit k = true → (m2 / 2).testBit k = false := fun k hk => by
      rw [Nat.testBit_div_two] at hk ⊢; exact hdisj (k + 1) hk
    rw [← Nat.testBit_div_two, show (m1 + m2) / 2 = m1 / 2 + m2 / 2 by omega,
      testBit_add_of_disj n (m1 / 2) (m2 / 2) hrec, Nat.testBit_div_two, Nat.testBit_div_two]

lemma bitAt_add_of_disj {m1 m2 : ℕ} (hdisj : ∀ n, bitAt m1 n = true → bitAt m2 n = false) (n : ℕ) :
    bitAt (m1 + m2) n = (bitAt m1 n || bitAt m2 n) := by
  simp only [bitAt_eq_testBit] at hdisj ⊢; exact testBit_add_of_disj n m1 m2 hdisj

lemma cover_of_sorted_pow {l : List ℕ} {m : ℕ} (hs : isStrictSorted l = true) (hm : listPowSum l = m) :
    ∀ x, bitAt m x = true → x ∈ l := fun x hx => (bitAt_listPowSum hs x).1 (hm.symm ▸ hx)

lemma cover_add {l1 l2 : List ℕ} {m1 m2 : ℕ}
    (h1 : ∀ x, bitAt m1 x = true → x ∈ l1) (h2 : ∀ x, bitAt m2 x = true → x ∈ l2)
    (hd : ∀ x, bitAt m1 x = true → bitAt m2 x = false) :
    ∀ x, bitAt (m1 + m2) x = true → x ∈ l1 ++ l2 := fun x hx => by
  rw [bitAt_add_of_disj hd, Bool.or_eq_true] at hx
  rcases hx with hx1 | hx2
  · exact List.mem_append_left _ (h1 x hx1)
  · exact List.mem_append_right _ (h2 x hx2)

lemma disj_of_cover_check {l1 : List ℕ} {m1 m2 : ℕ}
    (h1 : ∀ x, bitAt m1 x = true → x ∈ l1) (hchk : l1.all (fun x => !bitAt m2 x) = true) :
    ∀ n, bitAt m1 n = true → bitAt m2 n = false := fun n hn => by
  simpa using List.all_eq_true.1 hchk n (h1 n hn)

lemma disj_symm {a b : ℕ} (h : ∀ n, bitAt a n = true → bitAt b n = false) :
    ∀ n, bitAt b n = true → bitAt a n = false := fun n hb => by
  cases ha : bitAt a n <;> simp_all

lemma disj_add_left {a b c : ℕ} (hac : ∀ n, bitAt a n = true → bitAt c n = false)
    (hbc : ∀ n, bitAt b n = true → bitAt c n = false) (hab : ∀ n, bitAt a n = true → bitAt b n = false) :
    ∀ n, bitAt (a + b) n = true → bitAt c n = false := fun n hn => by
  rw [bitAt_add_of_disj hab, Bool.or_eq_true] at hn; rcases hn with h | h <;> [exact hac n h; exact hbc n h]

lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

lemma card_filter_bitAt (m : ℕ) (l : List ℕ)
    (hs : isStrictSorted l = true) (hmask : listPowSum l = m) (hlt : ∀ x ∈ l, x < 2187) :
    (Finset.univ.filter fun v : Vec7 => bitAt m (encodeVec7 v).val = true).card = l.length := by
  have hmem : ∀ v : Vec7, bitAt m (encodeVec7 v).val = true ↔ (encodeVec7 v).val ∈ l := fun v => by
    rw [← hmask, bitAt_listPowSum hs]
  rw [← List.toFinset_card_of_nodup (isStrictSorted_nodup hs)]
  refine Finset.card_bij (fun v _ => (encodeVec7 v).val)
    (fun v hv => List.mem_toFinset.2 ((hmem v).1 (Finset.mem_filter.1 hv).2))
    (fun u _ v _ huv => encodeVec7_inj (Fin.ext huv)) fun n hn => ?_
  have hnl : n ∈ l := List.mem_toFinset.1 hn
  exact ⟨decodeVec7 n, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem _).2 (by rw [encodeVec7_decodeVec7 n (hlt n hnl)]; exact hnl)⟩,
    encodeVec7_decodeVec7 n (hlt n hnl)⟩

def checkNoDistinctThirdSym : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: xs, mForb => (xs.all fun b => !bitAt mForb (thirdId a b)) && checkNoDistinctThirdSym xs mForb

private lemma checkNoDistinctThirdSym_mem {l : List ℕ} {mForb : ℕ} (h : checkNoDistinctThirdSym l mForb = true) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → bitAt mForb (thirdId a b) = false := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [checkNoDistinctThirdSym, Bool.and_eq_true] at h
    have hxs := List.all_eq_true.1 h.1
    intro a ha b hb hne
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · simpa using hxs b hb'
    · rw [thirdId_comm]; simpa using hxs a ha'
    · exact ih h.2 a ha' b hb' hne

lemma checkNoDistinctThirdSym_sound {l : List ℕ} {m mforb : ℕ}
    (hcov : ∀ x, bitAt m x = true → x ∈ l) (h : checkNoDistinctThirdSym l mforb = true) :
    ∀ u v w : Vec7, bitAt m (encodeVec7 u).val = true → bitAt m (encodeVec7 v).val = true →
      bitAt mforb (encodeVec7 w).val = true → u ≠ v → u + v + w ≠ 0 := fun u v w hu hv hw hne hsum => by
  have hf := checkNoDistinctThirdSym_mem h _ (hcov _ hu) _ (hcov _ hv) (fun heq => hne ((encodeVec7_eq_iff u v).1 heq))
  rw [zero_sum_iff_thirdId] at hsum; rw [hsum] at hw; exact Bool.false_ne_true (hf.symm.trans hw)

def checkIso (lIso lFull : List ℕ) (mFull : ℕ) : Bool :=
  lIso.all fun e => lFull.all fun b => (e == b) || !bitAt mFull (thirdId e b)

lemma zmod3_add_self_cancel (e v : Vec7) (h : e + e + v = 0) : v = e := by
  funext j; have hj := congrFun h j
  have h3' : e j + e j + e j = 0 := by
    have hc := (e j).val_lt; apply ZMod.val_injective; rw [ZMod.val_add, ZMod.val_add]
    change (((e j).val + (e j).val) % 3 + (e j).val) % 3 = 0; omega
  exact add_left_cancel (hj.trans h3'.symm)

lemma checkIso_sound {lIso lFull : List ℕ} {mIso mFull : ℕ}
    (hcovIso : ∀ x, bitAt mIso x = true → x ∈ lIso) (hcovFull : ∀ x, bitAt mFull x = true → x ∈ lFull)
    (h : checkIso lIso lFull mFull = true) :
    ∀ e u v : Vec7, bitAt mIso (encodeVec7 e).val = true → bitAt mFull (encodeVec7 u).val = true →
      bitAt mFull (encodeVec7 v).val = true → e + u + v = 0 → u = e ∧ v = e := by
  intro e u v he hu hv hsum
  have h2 := (List.all_eq_true.1 ((List.all_eq_true.1 h) _ (hcovIso _ he))) _ (hcovFull _ hu)
  rw [(zero_sum_iff_thirdId e u v).1 hsum] at hv
  simp only [hv, Bool.not_true, Bool.or_false, beq_iff_eq] at h2
  have hue : u = e := (encodeVec7_eq_iff u e).1 h2.symm; rw [hue] at hsum
  exact ⟨hue, zmod3_add_self_cancel e v hsum⟩

lemma checkCapSym_sound {l : List ℕ} {m : ℕ}
    (hcov : ∀ x, bitAt m x = true → x ∈ l) (h : checkNoDistinctThirdSym l m = true) :
    IsCapSet (Finset.univ.filter fun v : Vec7 => bitAt m (encodeVec7 v).val = true) := fun a ha b hb c hc hsum => by
  rw [Finset.mem_filter] at ha hb hc
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, (zmod3_add_self_cancel a c hsum).symm⟩
  · exact absurd hsum (checkNoDistinctThirdSym_sound hcov h a b c ha.2 hb.2 hc.2 hab)

def maskColor3 (m1 m2 : ℕ) (v : Vec7) : ZMod 3 :=
  if bitAt m1 (encodeVec7 v).val then 1 else if bitAt m2 (encodeVec7 v).val then 2 else 0

lemma maskColor3_fiber_iff {m0 m1 m2 mAll : ℕ} (hall : mAll = m0 + m1 + m2)
    (d01 : ∀ n, bitAt m0 n = true → bitAt m1 n = false) (d02 : ∀ n, bitAt m0 n = true → bitAt m2 n = false)
    (d12 : ∀ n, bitAt m1 n = true → bitAt m2 n = false) (v : Vec7) :
    ((bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = 0) ↔ bitAt m0 (encodeVec7 v).val = true) ∧
    ((bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = 1) ↔ bitAt m1 (encodeVec7 v).val = true) ∧
    ((bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = 2) ↔ bitAt m2 (encodeVec7 v).val = true) := by
  have hor : ∀ n, bitAt mAll n = (bitAt m0 n || bitAt m1 n || bitAt m2 n) := fun n => by
    rw [hall, bitAt_add_of_disj (disj_add_left d02 d12 d01), bitAt_add_of_disj d01]
  have h12 := disj_symm d12
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨ha, hc⟩; rw [hor] at ha; simp only [Bool.or_eq_true] at ha
    rcases ha with (h0 | h1) | h2
    · exact h0
    · exfalso; simp [maskColor3, h1] at hc
    · exfalso; simp [maskColor3, h12 _ h2, h2] at hc; exact absurd hc (by decide)
  · intro h0; exact ⟨by rw [hor, h0]; simp, by simp [maskColor3, d01 _ h0, d02 _ h0]⟩
  · rintro ⟨ha, hc⟩; rw [hor] at ha; simp only [Bool.or_eq_true] at ha
    rcases ha with (h0 | h1) | h2
    · exfalso; simp [maskColor3, d01 _ h0, d02 _ h0] at hc
    · exact h1
    · exfalso; simp [maskColor3, h12 _ h2, h2] at hc; exact absurd hc (by decide)
  · intro h1; exact ⟨by rw [hor, h1]; simp, by simp [maskColor3, h1]⟩
  · rintro ⟨ha, hc⟩; rw [hor] at ha; simp only [Bool.or_eq_true] at ha
    rcases ha with (h0 | h1) | h2
    · exfalso; simp [maskColor3, d01 _ h0, d02 _ h0] at hc; exact absurd hc (by decide)
    · exfalso; simp [maskColor3, h1] at hc; exact absurd hc (by decide)
    · exact h2
  · intro h2; exact ⟨by rw [hor, h2]; simp, by simp [maskColor3, h12 _ h2, h2]⟩

lemma maskColor3_zero_sum {l0 l1 l2 : List ℕ} {m0 m1 m2 mAll : ℕ}
    (hc0 : ∀ x, bitAt m0 x = true → x ∈ l0) (hc1 : ∀ x, bitAt m1 x = true → x ∈ l1)
    (hc2 : ∀ x, bitAt m2 x = true → x ∈ l2) (hall : mAll = m0 + m1 + m2)
    (d01 : ∀ n, bitAt m0 n = true → bitAt m1 n = false) (d02 : ∀ n, bitAt m0 n = true → bitAt m2 n = false)
    (d12 : ∀ n, bitAt m1 n = true → bitAt m2 n = false)
    (h001 : checkNoDistinctThirdSym l0 m1 = true) (h002 : checkNoDistinctThirdSym l0 m2 = true)
    (h110 : checkNoDistinctThirdSym l1 m0 = true) (h112 : checkNoDistinctThirdSym l1 m2 = true)
    (h220 : checkNoDistinctThirdSym l2 m0 = true) (h221 : checkNoDistinctThirdSym l2 m1 = true)
    (u v w : Vec7) (hu : bitAt mAll (encodeVec7 u).val = true)
    (hv : bitAt mAll (encodeVec7 v).val = true) (hw : bitAt mAll (encodeVec7 w).val = true)
    (hsum : u + v + w = 0) : maskColor3 m1 m2 u + maskColor3 m1 m2 v + maskColor3 m1 m2 w = 0 := by
  have hfib := maskColor3_fiber_iff hall d01 d02 d12
  have hcol : ∀ x : Vec7, bitAt mAll (encodeVec7 x).val = true →
      (bitAt m0 (encodeVec7 x).val = true ∧ maskColor3 m1 m2 x = 0) ∨
      (bitAt m1 (encodeVec7 x).val = true ∧ maskColor3 m1 m2 x = 1) ∨
      (bitAt m2 (encodeVec7 x).val = true ∧ maskColor3 m1 m2 x = 2) := fun x hx => by
    rcases zmod3_cases (maskColor3 m1 m2 x) with hc | hc | hc
    · exact Or.inl ⟨(hfib x).1.1 ⟨hx, hc⟩, hc⟩
    · exact Or.inr (Or.inl ⟨(hfib x).2.1.1 ⟨hx, hc⟩, hc⟩)
    · exact Or.inr (Or.inr ⟨(hfib x).2.2.1 ⟨hx, hc⟩, hc⟩)
  have contra : ∀ {ma mb : ℕ} {la : List ℕ},
      (∀ x, bitAt ma x = true → x ∈ la) → (∀ n, bitAt ma n = true → bitAt mb n = false) →
      checkNoDistinctThirdSym la mb = true → ∀ x y z : Vec7, x + y + z = 0 →
      bitAt ma (encodeVec7 x).val = true → bitAt ma (encodeVec7 y).val = true →
      bitAt mb (encodeVec7 z).val = true → False := fun hca hda hchk x y z hs hx hy hz => by
    apply checkNoDistinctThirdSym_sound hca hchk x y z hx hy hz _ hs
    intro hxy; subst hxy; rw [zmod3_add_self_cancel x z hs] at hz
    exact Bool.false_ne_true ((hda _ hx).symm.trans hz)
  have hsum_v : v + w + u = 0 := by rw [← hsum]; abel
  have hsum_w : w + u + v = 0 := by rw [← hsum]; abel
  rcases hcol u hu with ⟨hu0, hcu⟩ | ⟨hu1, hcu⟩ | ⟨hu2, hcu⟩ <;>
  rcases hcol v hv with ⟨hv0, hcv⟩ | ⟨hv1, hcv⟩ | ⟨hv2, hcv⟩ <;>
  rcases hcol w hw with ⟨hw0, hcw⟩ | ⟨hw1, hcw⟩ | ⟨hw2, hcw⟩
  · simp [hcu, hcv, hcw]
  · exact absurd (contra hc0 d01 h001 u v w hsum hu0 hv0 hw1) id
  · exact absurd (contra hc0 d02 h002 u v w hsum hu0 hv0 hw2) id
  · exact absurd (contra hc0 d01 h001 w u v hsum_w hw0 hu0 hv1) id
  · exact absurd (contra hc1 (disj_symm d01) h110 v w u hsum_v hv1 hw1 hu0) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc0 d02 h002 w u v hsum_w hw0 hu0 hv2) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc2 (disj_symm d02) h220 v w u hsum_v hv2 hw2 hu0) id
  · exact absurd (contra hc0 d01 h001 v w u hsum_v hv0 hw0 hu1) id
  · exact absurd (contra hc1 (disj_symm d01) h110 w u v hsum_w hw1 hu1 hv0) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc1 (disj_symm d01) h110 u v w hsum hu1 hv1 hw0) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc1 d12 h112 u v w hsum hu1 hv1 hw2) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc1 d12 h112 w u v hsum_w hw1 hu1 hv2) id
  · exact absurd (contra hc2 (disj_symm d12) h221 v w u hsum_v hv2 hw2 hu1) id
  · exact absurd (contra hc0 d02 h002 v w u hsum_v hv0 hw0 hu2) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc2 (disj_symm d02) h220 w u v hsum_w hw2 hu2 hv0) id
  · rw [hcu, hcv, hcw]; decide
  · exact absurd (contra hc1 d12 h112 v w u hsum_v hv1 hw1 hu2) id
  · exact absurd (contra hc2 (disj_symm d12) h221 w u v hsum_w hw2 hu2 hv1) id
  · exact absurd (contra hc2 (disj_symm d02) h220 u v w hsum hu2 hv2 hw0) id
  · exact absurd (contra hc2 (disj_symm d12) h221 u v w hsum hu2 hv2 hw1) id
  · rw [hcu, hcv, hcw]; decide

def maskUIso : ℕ := 0xa050000000000000000050280000000000000000000000000000000000008442000000000000000042210000000000000000000000000000000000002412000000000000000012090000000000000000000000000000000000000060300000000000000000301800000000000000000000000000000000000044220000000000000000221100000000000000000000000000000000000024120000000000000000120900000000000000000000000000000000000000c06000000000000000006030000000000000000000000000000000000000c06000000000000000006030000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def uIsoList : List ℕ := [340, 341, 349, 350, 421, 422, 430, 431, 580, 581, 589, 590, 661, 662, 670, 671, 824, 827, 833, 836, 905, 908, 914, 917, 1064, 1068, 1073, 1077, 1145, 1149, 1154, 1158, 1307, 1308, 1316, 1317, 1388, 1389, 1397, 1398, 1552, 1555, 1561, 1564, 1633, 1636, 1642, 1645, 1792, 1797, 1801, 1806, 1873, 1878, 1882, 1887, 2035, 2037, 2044, 2046, 2116, 2118, 2125, 2127]
lemma sorted_uIsoList : isStrictSorted uIsoList = true := by decide +kernel
lemma powSum_uIsoList : listPowSum uIsoList = maskUIso := by decide +kernel

def maskUAct0 : ℕ := 0x400000080000000000000000000000000000000000000000000000000000400000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000000000000000004000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def uAct0List : List ℕ := [1007, 1034, 1247, 1274, 1735, 1762, 1975, 2002]
lemma sorted_uAct0List : isStrictSorted uAct0List = true := by decide +kernel
lemma powSum_uAct0List : listPowSum uAct0List = maskUAct0 := by decide +kernel

def maskUActP : ℕ := 0x90000012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000120000000000000380000070000000000001c00000380000000381c300703860000000000002300000460000000000011800002300000002311b0046236000000000000000000000000000000000000000000000000000000000000000000000
def uActPList : List ℕ := [277, 278, 280, 281, 285, 289, 290, 294, 304, 305, 307, 308, 312, 316, 317, 321, 352, 353, 357, 379, 380, 384, 433, 434, 438, 460, 461, 465, 517, 518, 523, 524, 525, 532, 533, 534, 544, 545, 550, 551, 552, 559, 560, 561, 595, 596, 597, 622, 623, 624, 676, 677, 678, 703, 704, 705, 761, 764, 788, 791, 1489, 1492, 1516, 1519]
lemma sorted_uActPList : isStrictSorted uActPList = true := by decide +kernel
lemma powSum_uActPList : listPowSum uActPList = maskUActP := by decide +kernel

def maskUActM : ℕ := 0x28000005000000000000000000000000000000000000000000000000000021000004200000000000128000025000000000000940000128000000128940025128000000000000000000000000000000000000000000000000000000180000030000000000000000000000000000000000000000000000000000110000022000000000000980000130000000000004c00000980000000984c001309800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def uActMList : List ℕ := [767, 768, 771, 776, 777, 780, 794, 795, 798, 803, 804, 807, 839, 840, 843, 866, 867, 870, 920, 921, 924, 947, 948, 951, 1001, 1005, 1028, 1032, 1244, 1245, 1271, 1272, 1495, 1497, 1500, 1504, 1506, 1509, 1522, 1524, 1527, 1531, 1533, 1536, 1567, 1569, 1572, 1594, 1596, 1599, 1648, 1650, 1653, 1675, 1677, 1680, 1729, 1734, 1756, 1761, 1972, 1974, 1999, 2001]
lemma sorted_uActMList : isStrictSorted uActMList = true := by decide +kernel
lemma powSum_uActMList : listPowSum uActMList = maskUActM := by decide +kernel

def maskUAct : ℕ := maskUAct0 + maskUActP + maskUActM
def maskUAll : ℕ := 0xa0500000000000000000502800000006800000d00000000000000000000084420000000000000000422100000006100000c2000000000001280000252412000000009400001292090001289490251292000000000000000000000060300000000000000000301800000005800000b00000000000000000000044220000000000000000221100000005100000a2000000000000980000132412000000004c00000992090000984c901309920000000000000380000070c06000000001c00000386030000381c30070386000000000000230000046c060000000011800002360300002311b0046236000000000000000000000000000000000000000000000000000000000000000000000

def maskM0E : ℕ := 0x40000000000000000000200000000000000040200
def m0EList : List ℕ := [9, 18, 81, 162]
lemma sorted_m0EList : isStrictSorted m0EList = true := by decide +kernel
lemma powSum_m0EList : listPowSum m0EList = maskM0E := by decide +kernel

def maskM0C0 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def m0C0List : List ℕ := [980, 1222, 1706, 1948]
lemma sorted_m0C0List : isStrictSorted m0C0List = true := by decide +kernel
lemma powSum_m0C0List : listPowSum m0C0List = maskM0C0 := by decide +kernel

def maskM0C1 : ℕ := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000
def m0C1List : List ℕ := [247, 973, 1466, 1950]
lemma sorted_m0C1List : isStrictSorted m0C1List = true := by decide +kernel
lemma powSum_m0C1List : listPowSum m0C1List = maskM0C1 := by decide +kernel

def maskM0C2 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def m0C2List : List ℕ := [494, 733, 975, 1946]
lemma sorted_m0C2List : isStrictSorted m0C2List = true := by decide +kernel
lemma powSum_m0C2List : listPowSum m0C2List = maskM0C2 := by decide +kernel

def maskM0C : ℕ := maskM0C0 + maskM0C1 + maskM0C2
def maskM0 : ℕ := maskM0E + maskM0C

def maskMPIso : ℕ := 0x100800000000000000008804000000000000000040000000000000008040000000000000000000000000000000000000000000000000000000000000010080000000000000000080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000100000000000000020100000000000000000000008000000000000000000040000000000000008040000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000000002010000
def mPIsoList : List ℕ := [16, 25, 88, 169, 498, 507, 570, 651, 740, 749, 812, 893, 1366, 1375, 1447, 1456, 1710, 1719, 1782, 1850, 1859, 1863, 1931, 1940]
lemma sorted_mPIsoList : isStrictSorted mPIsoList = true := by decide +kernel
lemma powSum_mPIsoList : listPowSum mPIsoList = maskMPIso := by decide +kernel

def maskMPZ2 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mPZ2List : List ℕ := [1952]
lemma sorted_mPZ2List : isStrictSorted mPZ2List = true := by decide +kernel
lemma powSum_mPZ2List : listPowSum mPZ2List = maskMPZ2 := by decide +kernel

def maskMPsPIso : ℕ := 0x4020000804000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mPsPIsoList : List ℕ := [737, 1947, 2150, 2159, 2177, 2186]
lemma sorted_mPsPIsoList : isStrictSorted mPsPIsoList = true := by decide +kernel
lemma powSum_mPsPIsoList : listPowSum mPsPIsoList = maskMPsPIso := by decide +kernel

def maskMPsPCtr : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mPsPCtrList : List ℕ := [972]
lemma sorted_mPsPCtrList : isStrictSorted mPsPCtrList = true := by decide +kernel
lemma powSum_mPsPCtrList : listPowSum mPsPCtrList = maskMPsPCtr := by decide +kernel

def maskMPsPP : ℕ := 0xa0000014000000000200000000000000000200000000000000000000000000000000000000000000000000000000000000000008000001000000000008000001000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mPsPPList : List ℕ := [491, 612, 639, 684, 711, 981, 1053, 1094, 1096, 1121, 1123]
lemma sorted_mPsPPList : isStrictSorted mPsPPList = true := by decide +kernel
lemma powSum_mPsPPList : listPowSum mPsPPList = maskMPsPP := by decide +kernel

def maskMPsPQ : ℕ := 0x8000001000000000008000001000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000002800000500000000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mPsPQList : List ℕ := [990, 1134, 1184, 1186, 1211, 1213, 1465, 1584, 1611, 1656, 1683]
lemma sorted_mPsPQList : isStrictSorted mPsPQList = true := by decide +kernel
lemma powSum_mPsPQList : listPowSum mPsPQList = maskMPsPQ := by decide +kernel

def maskMPsMIso : ℕ := 0x20100004020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000
def mPsMIsoList : List ℕ := [251, 1945, 2069, 2078, 2096, 2105]
lemma sorted_mPsMIsoList : isStrictSorted mPsMIsoList = true := by decide +kernel
lemma powSum_mPsMIsoList : listPowSum mPsMIsoList = maskMPsMIso := by decide +kernel

def maskMPsMCtr : ℕ := 0x10
def mPsMCtrList : List ℕ := [4]
lemma sorted_mPsMCtrList : isStrictSorted mPsMCtrList = true := by decide +kernel
lemma powSum_mPsMCtrList : listPowSum mPsMCtrList = maskMPsMCtr := by decide +kernel

def maskMPsMP : ℕ := 0x2000000400000000000000080000010000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800001100000000002000000000000000002000
def mPsMPList : List ℕ := [13, 85, 128, 132, 155, 159, 1217, 1336, 1363, 1426, 1453]
lemma sorted_mPsMPList : isStrictSorted mPsMPList = true := by decide +kernel
lemma powSum_mPsMPList : listPowSum mPsMPList = maskMPsMP := by decide +kernel

def maskMPsMQ : ℕ := 0x80000010000000000000002000000400000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800001100000000400000000000000000000000000000000000400000
def mPsMQList : List ℕ := [22, 166, 200, 204, 227, 231, 1707, 1822, 1849, 1912, 1939]
lemma sorted_mPsMQList : isStrictSorted mPsMQList = true := by decide +kernel
lemma powSum_mPsMQList : listPowSum mPsMQList = maskMPsMQ := by decide +kernel

def maskMPsPAct : ℕ := maskMPsPCtr + maskMPsPP + maskMPsPQ
def maskMPsP : ℕ := maskMPsPIso + maskMPsPAct
def maskMPsMAct : ℕ := maskMPsMCtr + maskMPsMP + maskMPsMQ
def maskMPsM : ℕ := maskMPsMIso + maskMPsMAct
def maskMPRest : ℕ := maskMPZ2 + maskMPsP + maskMPsM
def maskMP : ℕ := maskMPIso + maskMPRest

def maskMMIso : ℕ := 0x20100000000000000000100800000000000000000000000000000000000000000000000002000000000000000000010000000000000002010000000002010000000000200000010080000000001000000000000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000040000000000000008040000000000000000000000800000000000000000004000000000000000804000
def mMIsoList : List ℕ := [14, 23, 86, 167, 258, 267, 330, 411, 1224, 1233, 1296, 1339, 1348, 1377, 1420, 1429, 1468, 1477, 1540, 1621, 1823, 1832, 1904, 1913]
lemma sorted_mMIsoList : isStrictSorted mMIsoList = true := by decide +kernel
lemma powSum_mMIsoList : listPowSum mMIsoList = maskMMIso := by decide +kernel

def maskMMZ2 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mMZ2List : List ℕ := [976]
lemma sorted_mMZ2List : isStrictSorted mMZ2List = true := by decide +kernel
lemma powSum_mMZ2List : listPowSum mMZ2List = maskMMZ2 := by decide +kernel

def maskMMsPIso : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000402000080400000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mMsPIsoList : List ℕ := [978, 1174, 1183, 1201, 1210, 1462]
lemma sorted_mMsPIsoList : isStrictSorted mMsPIsoList = true := by decide +kernel
lemma powSum_mMsPIsoList : listPowSum mMsPIsoList = maskMMsPIso := by decide +kernel

def maskMMsPCtr : ℕ := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mMsPCtrList : List ℕ := [1944]
lemma sorted_mMsPCtrList : isStrictSorted mMsPCtrList = true := by decide +kernel
lemma powSum_mMsPCtrList : listPowSum mMsPCtrList = maskMMsPCtr := by decide +kernel

def maskMMsPP : ℕ := 0xa0000014000000000200000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000200000000001000000200000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000
def mMsPPList : List ℕ := [250, 369, 396, 441, 468, 1953, 2025, 2066, 2068, 2093, 2095]
lemma sorted_mMsPPList : isStrictSorted mMsPPList = true := by decide +kernel
lemma powSum_mMsPPList : listPowSum mMsPPList = maskMMsPP := by decide +kernel

def maskMMsPQ : ℕ := 0x2800000500000000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000008000000000040000008000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mMsPQList : List ℕ := [734, 855, 882, 927, 954, 1962, 2106, 2156, 2158, 2183, 2185]
lemma sorted_mMsPQList : isStrictSorted mMsPQList = true := by decide +kernel
lemma powSum_mMsPQList : listPowSum mMsPQList = maskMMsPQ := by decide +kernel

def maskMMsMIso : ℕ := 0x2010000402000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def mMsMIsoList : List ℕ := [490, 974, 1093, 1102, 1120, 1129]
lemma sorted_mMsMIsoList : isStrictSorted mMsMIsoList = true := by decide +kernel
lemma powSum_mMsMIsoList : listPowSum mMsMIsoList = maskMMsMIso := by decide +kernel

def maskMMsMCtr : ℕ := 0x100
def mMsMCtrList : List ℕ := [8]
lemma sorted_mMsMCtrList : isStrictSorted mMsMCtrList = true := by decide +kernel
lemma powSum_mMsMCtrList : listPowSum mMsMCtrList = maskMMsMCtr := by decide +kernel

def maskMMsMP : ℕ := 0x20000004000000000000000800000100000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000280000000020000000000000000020000
def mMsMPList : List ℕ := [17, 89, 127, 129, 154, 156, 1218, 1340, 1367, 1430, 1457]
lemma sorted_mMsMPList : isStrictSorted mMsMPList = true := by decide +kernel
lemma powSum_mMsMPList : listPowSum mMsMPList = maskMMsMP := by decide +kernel

def maskMMsMQ : ℕ := 0x800000100000000000000020000004000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000280000004000000000000000000000000000000000004000000
def mMsMQList : List ℕ := [26, 170, 199, 201, 226, 228, 1702, 1826, 1853, 1916, 1943]
lemma sorted_mMsMQList : isStrictSorted mMsMQList = true := by decide +kernel
lemma powSum_mMsMQList : listPowSum mMsMQList = maskMMsMQ := by decide +kernel

def maskMMsPAct : ℕ := maskMMsPCtr + maskMMsPP + maskMMsPQ
def maskMMsP : ℕ := maskMMsPIso + maskMMsPAct
def maskMMsMAct : ℕ := maskMMsMCtr + maskMMsMP + maskMMsMQ
def maskMMsM : ℕ := maskMMsMIso + maskMMsMAct
def maskMMRest : ℕ := maskMMZ2 + maskMMsP + maskMMsM
def maskMM : ℕ := maskMMIso + maskMMRest
def maskMAll : ℕ := 0x6820000d040000000000601a000403400000000020000000000000004035f980800130100000000008826000104c0000000004000000000000000804c400008000001000000002008000001000000000010000000000000002016432080006410000000000280c80010190000000001000000000000000201462c020005804000000000420b000041600000000020000000000000004035f000040000008000000020040000008000000000100000000000000020126000008000001000000008008000001000000000040000000000000008044c00001000000200000008001000000200000000040000000000000008040c80009c00001380000006c49c00001380000000036200000000000006c76310

end

end C4aCapSet
