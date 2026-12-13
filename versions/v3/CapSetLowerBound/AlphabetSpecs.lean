module

public import CapSetLowerBound.AlphabetCoreAndMasks
public import CapSetLowerBound.SpectralTwoColor

/-!
# Verified 7D Alphabet Specifications (`U_iso`, `U_act`, `M`, Star Fibers)

Instantiates `alphabet7DSpec : Alphabet7DSpec`, proves the 3-coloring and fiber cap-set
properties of `U_act` and `M_0`, and builds the 83-point `mPFiberSpec` / `mMFiberSpec`
hierarchies from the leaf masks in `AlphabetCoreAndMasks`.
-/

@[expose] public section

namespace C4aCapSet

section

lemma cov_uIso : ∀ x, bitAt maskUIso x = true → x ∈ uIsoList :=
  cover_of_sorted_pow sorted_uIsoList powSum_uIsoList
lemma cov_uAct0 : ∀ x, bitAt maskUAct0 x = true → x ∈ uAct0List :=
  cover_of_sorted_pow sorted_uAct0List powSum_uAct0List
lemma cov_uActP : ∀ x, bitAt maskUActP x = true → x ∈ uActPList :=
  cover_of_sorted_pow sorted_uActPList powSum_uActPList
lemma cov_uActM : ∀ x, bitAt maskUActM x = true → x ∈ uActMList :=
  cover_of_sorted_pow sorted_uActMList powSum_uActMList

lemma uAct_d01 : ∀ n, bitAt maskUAct0 n = true → bitAt maskUActP n = false :=
  disj_of_cover_check cov_uAct0 (by decide +kernel)
lemma uAct_d02 : ∀ n, bitAt maskUAct0 n = true → bitAt maskUActM n = false :=
  disj_of_cover_check cov_uAct0 (by decide +kernel)
lemma uAct_d12 : ∀ n, bitAt maskUActP n = true → bitAt maskUActM n = false :=
  disj_of_cover_check cov_uActP (by decide +kernel)

def uActList : List ℕ := uAct0List ++ uActPList ++ uActMList
lemma cov_uAct : ∀ x, bitAt maskUAct x = true → x ∈ uActList :=
  cover_add (cover_add cov_uAct0 cov_uActP uAct_d01) cov_uActM (disj_add_left uAct_d02 uAct_d12 uAct_d01)

lemma maskUAll_eq_add : maskUAll = maskUIso + maskUAct := by decide +kernel
lemma disj_UIso_UAct : ∀ n, bitAt maskUIso n = true → bitAt maskUAct n = false :=
  disj_of_cover_check cov_uIso (by decide +kernel)
def uAllList : List ℕ := uIsoList ++ uActList
lemma cov_uAll : ∀ x, bitAt maskUAll x = true → x ∈ uAllList := by
  intro x hx; rw [maskUAll_eq_add] at hx; exact cover_add cov_uIso cov_uAct disj_UIso_UAct x hx

private lemma cov_m0E : ∀ x, bitAt maskM0E x = true → x ∈ m0EList := cover_of_sorted_pow sorted_m0EList powSum_m0EList
private lemma cov_m0C0 : ∀ x, bitAt maskM0C0 x = true → x ∈ m0C0List := cover_of_sorted_pow sorted_m0C0List powSum_m0C0List
private lemma cov_m0C1 : ∀ x, bitAt maskM0C1 x = true → x ∈ m0C1List := cover_of_sorted_pow sorted_m0C1List powSum_m0C1List
private lemma cov_m0C2 : ∀ x, bitAt maskM0C2 x = true → x ∈ m0C2List := cover_of_sorted_pow sorted_m0C2List powSum_m0C2List

private lemma m0C_d01 : ∀ n, bitAt maskM0C0 n = true → bitAt maskM0C1 n = false := disj_of_cover_check cov_m0C0 (by decide +kernel)
private lemma m0C_d02 : ∀ n, bitAt maskM0C0 n = true → bitAt maskM0C2 n = false := disj_of_cover_check cov_m0C0 (by decide +kernel)
private lemma m0C_d12 : ∀ n, bitAt maskM0C1 n = true → bitAt maskM0C2 n = false := disj_of_cover_check cov_m0C1 (by decide +kernel)
private def m0CList : List ℕ := m0C0List ++ m0C1List ++ m0C2List
private lemma cov_m0C : ∀ x, bitAt maskM0C x = true → x ∈ m0CList :=
  cover_add (cover_add cov_m0C0 cov_m0C1 m0C_d01) cov_m0C2 (disj_add_left m0C_d02 m0C_d12 m0C_d01)
private lemma m0E_disj_m0C : ∀ n, bitAt maskM0E n = true → bitAt maskM0C n = false := disj_of_cover_check cov_m0E (by decide +kernel)
private def m0List : List ℕ := m0EList ++ m0CList
private lemma cov_m0 : ∀ x, bitAt maskM0 x = true → x ∈ m0List := cover_add cov_m0E cov_m0C m0E_disj_m0C

lemma cov_mPIso : ∀ x, bitAt maskMPIso x = true → x ∈ mPIsoList := cover_of_sorted_pow sorted_mPIsoList powSum_mPIsoList
lemma cov_mPZ2 : ∀ x, bitAt maskMPZ2 x = true → x ∈ mPZ2List := cover_of_sorted_pow sorted_mPZ2List powSum_mPZ2List
lemma cov_mPsPIso : ∀ x, bitAt maskMPsPIso x = true → x ∈ mPsPIsoList := cover_of_sorted_pow sorted_mPsPIsoList powSum_mPsPIsoList
lemma cov_mPsPCtr : ∀ x, bitAt maskMPsPCtr x = true → x ∈ mPsPCtrList := cover_of_sorted_pow sorted_mPsPCtrList powSum_mPsPCtrList
lemma cov_mPsPP : ∀ x, bitAt maskMPsPP x = true → x ∈ mPsPPList := cover_of_sorted_pow sorted_mPsPPList powSum_mPsPPList
lemma cov_mPsPQ : ∀ x, bitAt maskMPsPQ x = true → x ∈ mPsPQList := cover_of_sorted_pow sorted_mPsPQList powSum_mPsPQList
lemma cov_mPsMIso : ∀ x, bitAt maskMPsMIso x = true → x ∈ mPsMIsoList := cover_of_sorted_pow sorted_mPsMIsoList powSum_mPsMIsoList
lemma cov_mPsMCtr : ∀ x, bitAt maskMPsMCtr x = true → x ∈ mPsMCtrList := cover_of_sorted_pow sorted_mPsMCtrList powSum_mPsMCtrList
lemma cov_mPsMP : ∀ x, bitAt maskMPsMP x = true → x ∈ mPsMPList := cover_of_sorted_pow sorted_mPsMPList powSum_mPsMPList
lemma cov_mPsMQ : ∀ x, bitAt maskMPsMQ x = true → x ∈ mPsMQList := cover_of_sorted_pow sorted_mPsMQList powSum_mPsMQList

lemma cov_mMIso : ∀ x, bitAt maskMMIso x = true → x ∈ mMIsoList := cover_of_sorted_pow sorted_mMIsoList powSum_mMIsoList
lemma cov_mMZ2 : ∀ x, bitAt maskMMZ2 x = true → x ∈ mMZ2List := cover_of_sorted_pow sorted_mMZ2List powSum_mMZ2List
lemma cov_mMsPIso : ∀ x, bitAt maskMMsPIso x = true → x ∈ mMsPIsoList := cover_of_sorted_pow sorted_mMsPIsoList powSum_mMsPIsoList
lemma cov_mMsPCtr : ∀ x, bitAt maskMMsPCtr x = true → x ∈ mMsPCtrList := cover_of_sorted_pow sorted_mMsPCtrList powSum_mMsPCtrList
lemma cov_mMsPP : ∀ x, bitAt maskMMsPP x = true → x ∈ mMsPPList := cover_of_sorted_pow sorted_mMsPPList powSum_mMsPPList
lemma cov_mMsPQ : ∀ x, bitAt maskMMsPQ x = true → x ∈ mMsPQList := cover_of_sorted_pow sorted_mMsPQList powSum_mMsPQList
lemma cov_mMsMIso : ∀ x, bitAt maskMMsMIso x = true → x ∈ mMsMIsoList := cover_of_sorted_pow sorted_mMsMIsoList powSum_mMsMIsoList
lemma cov_mMsMCtr : ∀ x, bitAt maskMMsMCtr x = true → x ∈ mMsMCtrList := cover_of_sorted_pow sorted_mMsMCtrList powSum_mMsMCtrList
lemma cov_mMsMP : ∀ x, bitAt maskMMsMP x = true → x ∈ mMsMPList := cover_of_sorted_pow sorted_mMsMPList powSum_mMsMPList
lemma cov_mMsMQ : ∀ x, bitAt maskMMsMQ x = true → x ∈ mMsMQList := cover_of_sorted_pow sorted_mMsMQList powSum_mMsMQList

def mPsPActList : List ℕ := mPsPCtrList ++ mPsPPList ++ mPsPQList
def mPsPList : List ℕ := mPsPIsoList ++ mPsPActList
def mPsMActList : List ℕ := mPsMCtrList ++ mPsMPList ++ mPsMQList
def mPsMList : List ℕ := mPsMIsoList ++ mPsMActList
def mPRestList : List ℕ := mPZ2List ++ mPsPList ++ mPsMList
def mPList : List ℕ := mPIsoList ++ mPRestList

def mMsPActList : List ℕ := mMsPCtrList ++ mMsPPList ++ mMsPQList
def mMsPList : List ℕ := mMsPIsoList ++ mMsPActList
def mMsMActList : List ℕ := mMsMCtrList ++ mMsMPList ++ mMsMQList
def mMsMList : List ℕ := mMsMIsoList ++ mMsMActList
def mMRestList : List ℕ := mMZ2List ++ mMsPList ++ mMsMList
def mMList : List ℕ := mMIsoList ++ mMRestList

lemma cov_tri {l0 l1 l2 : List ℕ} {m0 m1 m2 : ℕ}
    (h0 : ∀ x, bitAt m0 x = true → x ∈ l0) (h1 : ∀ x, bitAt m1 x = true → x ∈ l1)
    (h2 : ∀ x, bitAt m2 x = true → x ∈ l2)
    (d01 : ∀ n, bitAt m0 n = true → bitAt m1 n = false) (d02 : ∀ n, bitAt m0 n = true → bitAt m2 n = false)
    (d12 : ∀ n, bitAt m1 n = true → bitAt m2 n = false) :
    ∀ x, bitAt (m0 + m1 + m2) x = true → x ∈ l0 ++ l1 ++ l2 :=
  cover_add (cover_add h0 h1 d01) h2 (disj_add_left d02 d12 d01)

lemma cov_mPsP : ∀ x, bitAt maskMPsP x = true → x ∈ mPsPList :=
  cover_add cov_mPsPIso (cov_tri cov_mPsPCtr cov_mPsPP cov_mPsPQ (disj_of_cover_check cov_mPsPCtr (by decide +kernel))
    (disj_of_cover_check cov_mPsPCtr (by decide +kernel)) (disj_of_cover_check cov_mPsPP (by decide +kernel)))
    (disj_of_cover_check cov_mPsPIso (by decide +kernel))

lemma cov_mPsM : ∀ x, bitAt maskMPsM x = true → x ∈ mPsMList :=
  cover_add cov_mPsMIso (cov_tri cov_mPsMCtr cov_mPsMP cov_mPsMQ (disj_of_cover_check cov_mPsMCtr (by decide +kernel))
    (disj_of_cover_check cov_mPsMCtr (by decide +kernel)) (disj_of_cover_check cov_mPsMP (by decide +kernel)))
    (disj_of_cover_check cov_mPsMIso (by decide +kernel))

lemma mP_d01 : ∀ n, bitAt maskMPZ2 n = true → bitAt maskMPsP n = false := disj_of_cover_check cov_mPZ2 (by decide +kernel)
lemma mP_d02 : ∀ n, bitAt maskMPZ2 n = true → bitAt maskMPsM n = false := disj_of_cover_check cov_mPZ2 (by decide +kernel)
lemma mP_d12 : ∀ n, bitAt maskMPsP n = true → bitAt maskMPsM n = false := disj_of_cover_check cov_mPsP (by decide +kernel)
lemma cov_mP : ∀ x, bitAt maskMP x = true → x ∈ mPList :=
  cover_add cov_mPIso (cov_tri cov_mPZ2 cov_mPsP cov_mPsM mP_d01 mP_d02 mP_d12) (disj_of_cover_check cov_mPIso (by decide +kernel))

lemma cov_mMsP : ∀ x, bitAt maskMMsP x = true → x ∈ mMsPList :=
  cover_add cov_mMsPIso (cov_tri cov_mMsPCtr cov_mMsPP cov_mMsPQ (disj_of_cover_check cov_mMsPCtr (by decide +kernel))
    (disj_of_cover_check cov_mMsPCtr (by decide +kernel)) (disj_of_cover_check cov_mMsPP (by decide +kernel)))
    (disj_of_cover_check cov_mMsPIso (by decide +kernel))

lemma cov_mMsM : ∀ x, bitAt maskMMsM x = true → x ∈ mMsMList :=
  cover_add cov_mMsMIso (cov_tri cov_mMsMCtr cov_mMsMP cov_mMsMQ (disj_of_cover_check cov_mMsMCtr (by decide +kernel))
    (disj_of_cover_check cov_mMsMCtr (by decide +kernel)) (disj_of_cover_check cov_mMsMP (by decide +kernel)))
    (disj_of_cover_check cov_mMsMIso (by decide +kernel))

lemma mM_d01 : ∀ n, bitAt maskMMZ2 n = true → bitAt maskMMsP n = false := disj_of_cover_check cov_mMZ2 (by decide +kernel)
lemma mM_d02 : ∀ n, bitAt maskMMZ2 n = true → bitAt maskMMsM n = false := disj_of_cover_check cov_mMZ2 (by decide +kernel)
lemma mM_d12 : ∀ n, bitAt maskMMsP n = true → bitAt maskMMsM n = false := disj_of_cover_check cov_mMsP (by decide +kernel)
lemma cov_mM : ∀ x, bitAt maskMM x = true → x ∈ mMList :=
  cover_add cov_mMIso (cov_tri cov_mMZ2 cov_mMsP cov_mMsM mM_d01 mM_d02 mM_d12) (disj_of_cover_check cov_mMIso (by decide +kernel))

private lemma maskMAll_eq_add : maskMAll = maskM0 + maskMP + maskMM := by decide +kernel
private lemma mAll_d01 : ∀ n, bitAt maskM0 n = true → bitAt maskMP n = false := disj_of_cover_check cov_m0 (by decide +kernel)
private lemma mAll_d02 : ∀ n, bitAt maskM0 n = true → bitAt maskMM n = false := disj_of_cover_check cov_m0 (by decide +kernel)
private lemma mAll_d12 : ∀ n, bitAt maskMP n = true → bitAt maskMM n = false := disj_of_cover_check cov_mP (by decide +kernel)
private def mAllList : List ℕ := m0List ++ mPList ++ mMList
private lemma cov_mAll : ∀ x, bitAt maskMAll x = true → x ∈ mAllList := by
  intro x hx; rw [maskMAll_eq_add] at hx; exact cov_tri cov_m0 cov_mP cov_mM mAll_d01 mAll_d02 mAll_d12 x hx

private def checkNoThirdSlice (la lb : List ℕ) (mForb : ℕ) : Bool :=
  la.all fun a => lb.all fun b => (b < a) || !bitAt mForb (thirdId a b)

private lemma chkMU_m0 : checkNoThirdSlice m0List mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mPI : checkNoThirdSlice mPIsoList mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mP1 : checkNoThirdSlice (mPZ2List ++ mPsPList) mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mP2 : checkNoThirdSlice mPsMList mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mMI : checkNoThirdSlice mMIsoList mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mM1 : checkNoThirdSlice (mMZ2List ++ mMsPList) mAllList maskUAll = true := by decide +kernel
private lemma chkMU_mM2 : checkNoThirdSlice mMsMList mAllList maskUAll = true := by decide +kernel

private lemma checkNoThird_M_U : checkNoThirdSlice mAllList mAllList maskUAll = true := by
  refine List.all_eq_true.2 fun a ha => ?_
  simp only [mAllList, mPList, mPRestList, mMList, mMRestList, List.mem_append] at ha
  rcases ha with ((h0 | (hpi | ((hpz | hpsp) | hpsm))) | (hmi | ((hmz | hmsp) | hmsm)))
  · exact List.all_eq_true.1 chkMU_m0 a h0
  · exact List.all_eq_true.1 chkMU_mPI a hpi
  · exact List.all_eq_true.1 chkMU_mP1 a (List.mem_append_left _ hpz)
  · exact List.all_eq_true.1 chkMU_mP1 a (List.mem_append_right _ hpsp)
  · exact List.all_eq_true.1 chkMU_mP2 a hpsm
  · exact List.all_eq_true.1 chkMU_mMI a hmi
  · exact List.all_eq_true.1 chkMU_mM1 a (List.mem_append_left _ hmz)
  · exact List.all_eq_true.1 chkMU_mM1 a (List.mem_append_right _ hmsp)
  · exact List.all_eq_true.1 chkMU_mM2 a hmsm

lemma color_excl_M_U (m1 m2 u : Vec7) (hm1 : bitAt maskMAll (encodeVec7 m1).val = true)
    (hm2 : bitAt maskMAll (encodeVec7 m2).val = true) (hu : bitAt maskUAll (encodeVec7 u).val = true) :
    m1 + m2 + u ≠ 0 := by
  intro hsum
  have ha := cov_mAll _ hm1; have hb := cov_mAll _ hm2
  have hchk := List.all_eq_true.1 checkNoThird_M_U
  have hle_case : ∀ x y : ℕ, x ∈ mAllList → y ∈ mAllList → x ≤ y → bitAt maskUAll (thirdId x y) = false := by
    intro x y hx hy hxy
    have h2 := List.all_eq_true.1 (hchk x hx) y hy
    simpa [decide_eq_false (by omega : ¬(y < x))] using h2
  have hfalse : bitAt maskUAll (thirdId (encodeVec7 m1).val (encodeVec7 m2).val) = false := by
    by_cases hle : (encodeVec7 m1).val ≤ (encodeVec7 m2).val
    · exact hle_case _ _ ha hb hle
    · rw [thirdId_comm]; exact hle_case _ _ hb ha (by omega)
  rw [(zero_sum_iff_thirdId m1 m2 u).1 hsum] at hu
  exact Bool.false_ne_true (hfalse.symm.trans hu)

abbrev InM (v : Vec7) : Prop := bitAt maskMAll (encodeVec7 v).val = true
abbrev InUAct (v : Vec7) : Prop := bitAt maskUAct (encodeVec7 v).val = true
abbrev InU (v : Vec7) : Prop := bitAt maskUAll (encodeVec7 v).val = true

def uIsoVec (i : Fin 64) : Vec7 := decodeVec7 (uIsoList.get ⟨i.val, (rfl : uIsoList.length = 64) ▸ i.isLt⟩)
private lemma uIsoList_lt : ∀ x ∈ uIsoList, x < 2187 := by decide +kernel

lemma uIsoVec_inj : Function.Injective uIsoVec := fun i j hij => by
  have h1 : (encodeVec7 (uIsoVec i)).val = (encodeVec7 (uIsoVec j)).val := by rw [hij]
  unfold uIsoVec at h1
  rw [encodeVec7_decodeVec7 _ (uIsoList_lt _ (List.get_mem _ _)),
    encodeVec7_decodeVec7 _ (uIsoList_lt _ (List.get_mem _ _))] at h1
  exact Fin.ext (congrArg Fin.val ((List.Nodup.get_inj_iff (isStrictSorted_nodup sorted_uIsoList)).1 h1))

lemma mem_maskUIso_iff (v : Vec7) : bitAt maskUIso (encodeVec7 v).val = true ↔ ∃ i : Fin 64, v = uIsoVec i := by
  rw [← powSum_uIsoList, bitAt_listPowSum sorted_uIsoList]
  constructor
  · intro hv; rcases List.mem_iff_get.1 hv with ⟨idx, hidx⟩
    refine ⟨⟨idx.val, lt_of_lt_of_eq idx.isLt rfl⟩, ?_⟩
    unfold uIsoVec; simp only [List.get_eq_getElem] at hidx ⊢; rw [hidx, decodeVec7_encodeVec7]
  · rintro ⟨i, rfl⟩; unfold uIsoVec
    rw [encodeVec7_decodeVec7 _ (uIsoList_lt _ (List.get_mem _ _))]; exact List.get_mem _ _

lemma inU_iff (v : Vec7) : InU v ↔ (∃ i : Fin 64, v = uIsoVec i) ∨ InUAct v := by
  unfold InU InUAct; rw [maskUAll_eq_add, bitAt_add_of_disj disj_UIso_UAct, Bool.or_eq_true, mem_maskUIso_iff]

lemma chkIso_U0 : checkIso uIsoList uIsoList maskUAll = true := by decide +kernel
lemma chkIso_U1 : checkIso uIsoList uAct0List maskUAll = true := by decide +kernel
lemma chkIso_U2 : checkIso uIsoList uActPList maskUAll = true := by decide +kernel
lemma chkIso_U3 : checkIso uIsoList uActMList maskUAll = true := by decide +kernel

lemma checkIso_UIso_UAll : checkIso uIsoList uAllList maskUAll = true := by
  refine List.all_eq_true.2 fun e he => List.all_eq_true.2 fun b hb => ?_
  simp only [uAllList, uActList, List.mem_append] at hb
  rcases hb with h0 | ((h1 | h2) | h3)
  · exact List.all_eq_true.1 (List.all_eq_true.1 chkIso_U0 e he) b h0
  · exact List.all_eq_true.1 (List.all_eq_true.1 chkIso_U1 e he) b h1
  · exact List.all_eq_true.1 (List.all_eq_true.1 chkIso_U2 e he) b h2
  · exact List.all_eq_true.1 (List.all_eq_true.1 chkIso_U3 e he) b h3

def alphabet7DSpec : Alphabet7DSpec where
  ValidA := InM; ValidB := InUAct; uIso := uIsoVec; uIso_inj := uIsoVec_inj
  disj := fun i v hv heq => by
    subst heq; exact Bool.false_ne_true ((disj_UIso_UAct _ ((mem_maskUIso_iff _).2 ⟨i, rfl⟩)).symm.trans hv)
  color_excl := fun m1 m2 u hm1 hm2 hu => color_excl_M_U m1 m2 u hm1 hm2 ((inU_iff u).2 hu)
  iso_line := fun i u2 u3 hu2 hu3 hsum =>
    checkIso_sound cov_uIso cov_uAll checkIso_UIso_UAll (uIsoVec i) u2 u3
      ((mem_maskUIso_iff _).2 ⟨i, rfl⟩) ((inU_iff u2).2 hu2) ((inU_iff u3).2 hu3) hsum

lemma card_maskColor3_fiber {l : List ℕ} {m1 m2 mAll mTarget : ℕ} {c : ZMod 3}
    (hfib_eq : ∀ v : Vec7, (bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = c) ↔
      bitAt mTarget (encodeVec7 v).val = true)
    (hs : isStrictSorted l = true) (hm : listPowSum l = mTarget) (hlt : ∀ x ∈ l, x < 2187) :
    (Finset.univ.filter fun v : Vec7 =>
      bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = c).card = l.length := by
  have hset : (Finset.univ.filter fun v : Vec7 =>
      bitAt mAll (encodeVec7 v).val = true ∧ maskColor3 m1 m2 v = c) =
      Finset.univ.filter fun v : Vec7 => bitAt mTarget (encodeVec7 v).val = true := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hfib_eq v
  rw [hset, card_filter_bitAt mTarget l hs hm hlt]

def phiU (v : Vec7) : ZMod 3 := maskColor3 maskUActP maskUActM v

lemma phiU_zero_sum {u v w : Vec7} (hu : InUAct u) (hv : InUAct v) (hw : InUAct w)
    (hsum : u + v + w = 0) : phiU u + phiU v + phiU w = 0 :=
  maskColor3_zero_sum cov_uAct0 cov_uActP cov_uActM rfl uAct_d01 uAct_d02 uAct_d12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v w hu hv hw hsum

lemma uAct_fiber_cap (c : ZMod 3) : IsCapSet (Finset.univ.filter fun v : Vec7 => InUAct v ∧ phiU v = c) := by
  have hfib := maskColor3_fiber_iff (mAll := maskUAct) rfl uAct_d01 uAct_d02 uAct_d12
  rcases zmod3_cases c with rfl | rfl | rfl
  · convert checkCapSym_sound cov_uAct0 (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).1
  · convert checkCapSym_sound cov_uActP (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).2.1
  · convert checkCapSym_sound cov_uActM (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).2.2

lemma uAct_fiber_card_0 : (Finset.univ.filter fun v : Vec7 => InUAct v ∧ phiU v = 0).card = 8 :=
  card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := maskUAct) rfl uAct_d01 uAct_d02 uAct_d12 v).1)
    sorted_uAct0List powSum_uAct0List (by decide +kernel)

lemma uAct_fiber_card_1 : (Finset.univ.filter fun v : Vec7 => InUAct v ∧ phiU v = 1).card = 64 :=
  card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := maskUAct) rfl uAct_d01 uAct_d02 uAct_d12 v).2.1)
    sorted_uActPList powSum_uActPList (by decide +kernel)

lemma uAct_fiber_card_2 : (Finset.univ.filter fun v : Vec7 => InUAct v ∧ phiU v = 2).card = 64 :=
  card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := maskUAct) rfl uAct_d01 uAct_d02 uAct_d12 v).2.2)
    sorted_uActMList powSum_uActMList (by decide +kernel)

def phiM (v : Vec7) : ZMod 3 := maskColor3 maskMP maskMM v
abbrev InM0 (v : Vec7) : Prop := bitAt maskM0 (encodeVec7 v).val = true
abbrev InMP (v : Vec7) : Prop := bitAt maskMP (encodeVec7 v).val = true
abbrev InMM (v : Vec7) : Prop := bitAt maskMM (encodeVec7 v).val = true

lemma phiM_zero_sum {u v w : Vec7} (hu : InM u) (hv : InM v) (hw : InM w)
    (hsum : u + v + w = 0) : phiM u + phiM v + phiM w = 0 :=
  maskColor3_zero_sum cov_m0 cov_mP cov_mM maskMAll_eq_add mAll_d01 mAll_d02 mAll_d12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) u v w hu hv hw hsum

lemma inM_phiM_iff (v : Vec7) :
    ((InM v ∧ phiM v = 0) ↔ InM0 v) ∧ ((InM v ∧ phiM v = 1) ↔ InMP v) ∧ ((InM v ∧ phiM v = 2) ↔ InMM v) :=
  maskColor3_fiber_iff maskMAll_eq_add mAll_d01 mAll_d02 mAll_d12 v

abbrev InM0E (v : Vec7) : Prop := bitAt maskM0E (encodeVec7 v).val = true
abbrev InM0C (v : Vec7) : Prop := bitAt maskM0C (encodeVec7 v).val = true

def projM0C (v : Vec7) : ZMod 3 := v ⟨1, by omega⟩ + v ⟨6, by omega⟩

lemma projM0C_zero_sum {u v w : Vec7} (h : u + v + w = 0) : projM0C u + projM0C v + projM0C w = 0 := by
  unfold projM0C
  have h1 : u ⟨1, by omega⟩ + v ⟨1, by omega⟩ + w ⟨1, by omega⟩ = 0 := congrFun h ⟨1, by omega⟩
  have h6 : u ⟨6, by omega⟩ + v ⟨6, by omega⟩ + w ⟨6, by omega⟩ = 0 := congrFun h ⟨6, by omega⟩
  linear_combination h1 + h6

lemma inM0E_imp_inM0 {v : Vec7} (h : InM0E v) : InM0 v := by
  unfold InM0; change bitAt (maskM0E + maskM0C) _ = true; rw [bitAt_add_of_disj m0E_disj_m0C, h, Bool.true_or]

lemma inM0C_imp_inM0 {v : Vec7} (h : InM0C v) : InM0 v := by
  unfold InM0; change bitAt (maskM0E + maskM0C) _ = true; rw [bitAt_add_of_disj m0E_disj_m0C, h, Bool.or_true]

lemma m0E_disj_C (v : Vec7) : ¬(InM0E v ∧ InM0C v) := fun ⟨h1, h2⟩ =>
  Bool.false_ne_true ((m0E_disj_m0C _ h1).symm.trans h2)

lemma m0E_isolated {e u v : Vec7} (he : InM0E e) (hu : InM0 u) (hv : InM0 v) (hsum : e + u + v = 0) :
    u = e ∧ v = e :=
  checkIso_sound cov_m0E cov_m0 (by decide +kernel) e u v he hu hv hsum

lemma card_m0E : (Finset.univ.filter fun v : Vec7 => InM0E v).card = 4 :=
  card_filter_bitAt maskM0E m0EList sorted_m0EList powSum_m0EList (by decide +kernel)

private lemma m0C_proj_eq_0 : m0C0List.all (fun n => ((n / 3) % 3 + (n / 729) % 3) % 3 == 0) = true := by decide +kernel
private lemma m0C_proj_eq_1 : m0C1List.all (fun n => ((n / 3) % 3 + (n / 729) % 3) % 3 == 1) = true := by decide +kernel
private lemma m0C_proj_eq_2 : m0C2List.all (fun n => ((n / 3) % 3 + (n / 729) % 3) % 3 == 2) = true := by decide +kernel

private lemma projM0C_eq_of_mem {v : Vec7} (hv : InM0C v) : projM0C v = maskColor3 maskM0C1 maskM0C2 v := by
  have hfib := maskColor3_fiber_iff (mAll := maskM0C) rfl m0C_d01 m0C_d02 m0C_d12 v
  have hv_val : (projM0C v).val = (((encodeVec7 v).val / 3) % 3 + ((encodeVec7 v).val / 729) % 3) % 3 := by
    unfold projM0C; rw [ZMod.val_add]
    have e1 : (encodeVec7 v).val / 3 % 3 = (v ⟨1, by omega⟩).val := by
      have := congrArg ZMod.val (congrFun (decodeVec7_encodeVec7 v) ⟨1, by omega⟩); rw [decodeVec7_val] at this; simpa using this
    have e6 : (encodeVec7 v).val / 729 % 3 = (v ⟨6, by omega⟩).val := by
      have := congrArg ZMod.val (congrFun (decodeVec7_encodeVec7 v) ⟨6, by omega⟩); rw [decodeVec7_val] at this; simpa using this
    rw [e1, e6]
  rcases zmod3_cases (maskColor3 maskM0C1 maskM0C2 v) with hc | hc | hc
  · have hq := List.all_eq_true.1 m0C_proj_eq_0 _ (cov_m0C0 _ (hfib.1.1 ⟨hv, hc⟩))
    simp only [beq_iff_eq] at hq; rw [hc]; apply ZMod.val_injective; rw [hv_val, hq]; rfl
  · have hq := List.all_eq_true.1 m0C_proj_eq_1 _ (cov_m0C1 _ (hfib.2.1.1 ⟨hv, hc⟩))
    simp only [beq_iff_eq] at hq; rw [hc]; apply ZMod.val_injective; rw [hv_val, hq]; rfl
  · have hq := List.all_eq_true.1 m0C_proj_eq_2 _ (cov_m0C2 _ (hfib.2.2.1 ⟨hv, hc⟩))
    simp only [beq_iff_eq] at hq; rw [hc]; apply ZMod.val_injective; rw [hv_val, hq]; rfl

private lemma m0C_fiber_iff (v : Vec7) :
    ((InM0C v ∧ projM0C v = 0) ↔ bitAt maskM0C0 (encodeVec7 v).val = true) ∧
    ((InM0C v ∧ projM0C v = 1) ↔ bitAt maskM0C1 (encodeVec7 v).val = true) ∧
    ((InM0C v ∧ projM0C v = 2) ↔ bitAt maskM0C2 (encodeVec7 v).val = true) := by
  have hfib := maskColor3_fiber_iff (mAll := maskM0C) rfl m0C_d01 m0C_d02 m0C_d12 v
  have rew : ∀ c : ZMod 3, (InM0C v ∧ projM0C v = c) ↔ (InM0C v ∧ maskColor3 maskM0C1 maskM0C2 v = c) := fun c =>
    ⟨fun ⟨hv, hp⟩ => ⟨hv, (projM0C_eq_of_mem hv).symm.trans hp⟩, fun ⟨hv, hc⟩ => ⟨hv, (projM0C_eq_of_mem hv).trans hc⟩⟩
  exact ⟨(rew 0).trans hfib.1, (rew 1).trans hfib.2.1, (rew 2).trans hfib.2.2⟩

lemma m0C_fiber_cap (c : ZMod 3) : IsCapSet (Finset.univ.filter fun v : Vec7 => InM0C v ∧ projM0C v = c) := by
  rcases zmod3_cases c with rfl | rfl | rfl
  · convert checkCapSym_sound cov_m0C0 (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (m0C_fiber_iff v).1
  · convert checkCapSym_sound cov_m0C1 (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (m0C_fiber_iff v).2.1
  · convert checkCapSym_sound cov_m0C2 (by decide +kernel) using 1
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (m0C_fiber_iff v).2.2

lemma m0C_fiber_card (c : ZMod 3) : (Finset.univ.filter fun v : Vec7 => InM0C v ∧ projM0C v = c).card = 4 := by
  have helper : ∀ {l : List ℕ} {mT : ℕ},
      (∀ v : Vec7, (InM0C v ∧ projM0C v = c) ↔ bitAt mT (encodeVec7 v).val = true) →
      isStrictSorted l = true → listPowSum l = mT → (∀ x ∈ l, x < 2187) → l.length = 4 →
      (Finset.univ.filter fun v : Vec7 => InM0C v ∧ projM0C v = c).card = 4 := by
    intro l mT hfeq hs hm hlt hlen
    have hset : (Finset.univ.filter fun v : Vec7 => InM0C v ∧ projM0C v = c) =
        Finset.univ.filter fun v : Vec7 => bitAt mT (encodeVec7 v).val = true := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hfeq v
    rw [hset, card_filter_bitAt mT l hs hm hlt, hlen]
  rcases zmod3_cases c with rfl | rfl | rfl
  · exact helper (fun v => (m0C_fiber_iff v).1) sorted_m0C0List powSum_m0C0List (by decide +kernel) rfl
  · exact helper (fun v => (m0C_fiber_iff v).2.1) sorted_m0C1List powSum_m0C1List (by decide +kernel) rfl
  · exact helper (fun v => (m0C_fiber_iff v).2.2) sorted_m0C2List powSum_m0C2List (by decide +kernel) rfl

structure StarFiberSpec (InS : Vec7 → Prop) where
  InIso : Vec7 → Prop
  InAct : Vec7 → Prop
  [decIso : DecidablePred InIso]
  [decAct : DecidablePred InAct]
  iso_sub : ∀ {v}, InIso v → InS v
  act_sub : ∀ {v}, InAct v → InS v
  disj : ∀ v, ¬(InIso v ∧ InAct v)
  isolated : ∀ {e u v}, InIso e → InS u → InS v → e + u + v = 0 → u = e ∧ v = e
  card_iso : (Finset.univ.filter InIso).card = 6
  chi : Vec7 → ZMod 3
  chi_zero_sum : ∀ {u v w}, InAct u → InAct v → InAct w → u + v + w = 0 → chi u + chi v + chi w = 0
  fiber_cap : ∀ c : ZMod 3, IsCapSet (Finset.univ.filter fun v => InAct v ∧ chi v = c)
  card_0 : (Finset.univ.filter fun v => InAct v ∧ chi v = 0).card = 1
  card_1 : (Finset.univ.filter fun v => InAct v ∧ chi v = 1).card = 11
  card_2 : (Finset.univ.filter fun v => InAct v ∧ chi v = 2).card = 11

attribute [instance] StarFiberSpec.decIso StarFiberSpec.decAct

structure MarkedNonzeroFiberSpec (InF : Vec7 → Prop) where
  InIso : Vec7 → Prop
  InRest : Vec7 → Prop
  [decIso : DecidablePred InIso]
  [decRest : DecidablePred InRest]
  iso_sub : ∀ {v}, InIso v → InF v
  rest_sub : ∀ {v}, InRest v → InF v
  disj : ∀ v, ¬(InIso v ∧ InRest v)
  isolated : ∀ {e u v}, InIso e → InF u → InF v → e + u + v = 0 → u = e ∧ v = e
  card_iso : (Finset.univ.filter InIso).card = 24
  psi : Vec7 → ZMod 3
  psi_zero_sum : ∀ {u v w}, InRest u → InRest v → InRest w → u + v + w = 0 → psi u + psi v + psi w = 0
  zero_cap : IsCapSet (Finset.univ.filter fun v => InRest v ∧ psi v = 0)
  card_zero : (Finset.univ.filter fun v => InRest v ∧ psi v = 0).card = 1
  starP : StarFiberSpec (fun v => InRest v ∧ psi v = 1)
  starM : StarFiberSpec (fun v => InRest v ∧ psi v = 2)

attribute [instance] MarkedNonzeroFiberSpec.decIso MarkedNonzeroFiberSpec.decRest

def mkStarFiberSpec {InS : Vec7 → Prop}
    (lIso lCtr lP lQ : List ℕ) (mIso mCtr mP mQ : ℕ)
    (hInS : ∀ v, InS v ↔ bitAt (mIso + (mCtr + mP + mQ)) (encodeVec7 v).val = true)
    (hsIso : isStrictSorted lIso = true) (hmIso : listPowSum lIso = mIso)
    (hsCtr : isStrictSorted lCtr = true) (hmCtr : listPowSum lCtr = mCtr)
    (hsP : isStrictSorted lP = true) (hmP : listPowSum lP = mP)
    (hsQ : isStrictSorted lQ = true) (hmQ : listPowSum lQ = mQ)
    (hIsoDisj : lIso.all (fun x => !bitAt (mCtr + mP + mQ) x) = true)
    (hIsoChk : checkIso lIso (lIso ++ (lCtr ++ lP ++ lQ)) (mIso + (mCtr + mP + mQ)) = true)
    (hIsoLt : ∀ x ∈ lIso, x < 2187) (hIsoLen : lIso.length = 6)
    (hd01c : lCtr.all (fun x => !bitAt mP x) = true) (hd02c : lCtr.all (fun x => !bitAt mQ x) = true)
    (hd12c : lP.all (fun x => !bitAt mQ x) = true)
    (h001 : checkNoDistinctThirdSym lCtr mP = true) (h002 : checkNoDistinctThirdSym lCtr mQ = true)
    (h110 : checkNoDistinctThirdSym lP mCtr = true) (h112 : checkNoDistinctThirdSym lP mQ = true)
    (h220 : checkNoDistinctThirdSym lQ mCtr = true) (h221 : checkNoDistinctThirdSym lQ mP = true)
    (hCap0 : checkNoDistinctThirdSym lCtr mCtr = true) (hCap1 : checkNoDistinctThirdSym lP mP = true)
    (hCap2 : checkNoDistinctThirdSym lQ mQ = true)
    (hLt0 : ∀ x ∈ lCtr, x < 2187) (hLen0 : lCtr.length = 1)
    (hLt1 : ∀ x ∈ lP, x < 2187) (hLen1 : lP.length = 11)
    (hLt2 : ∀ x ∈ lQ, x < 2187) (hLen2 : lQ.length = 11) : StarFiberSpec InS :=
  have hcIso := cover_of_sorted_pow hsIso hmIso; have hc0 := cover_of_sorted_pow hsCtr hmCtr
  have hcP := cover_of_sorted_pow hsP hmP; have hcQ := cover_of_sorted_pow hsQ hmQ
  have hd01 := disj_of_cover_check hc0 hd01c; have hd02 := disj_of_cover_check hc0 hd02c
  have hd12 := disj_of_cover_check hcP hd12c
  have hdisj := disj_of_cover_check hcIso hIsoDisj
  have hcFull := cover_add hcIso (cov_tri hc0 hcP hcQ hd01 hd02 hd12) hdisj
  { InIso := fun v => bitAt mIso (encodeVec7 v).val = true
    InAct := fun v => bitAt (mCtr + mP + mQ) (encodeVec7 v).val = true
    decIso := inferInstance
    decAct := inferInstance
    iso_sub := fun hv => (hInS _).2 (by rw [bitAt_add_of_disj hdisj, hv, Bool.true_or])
    act_sub := fun hv => (hInS _).2 (by rw [bitAt_add_of_disj hdisj, hv, Bool.or_true])
    disj := fun _ ⟨h1, h2⟩ => Bool.false_ne_true ((hdisj _ h1).symm.trans h2)
    isolated := fun he hu hv hsum => checkIso_sound hcIso hcFull hIsoChk _ _ _ he ((hInS _).1 hu) ((hInS _).1 hv) hsum
    card_iso := by rw [card_filter_bitAt mIso lIso hsIso hmIso hIsoLt, hIsoLen]
    chi := maskColor3 mP mQ
    chi_zero_sum := fun hu hv hw hsum =>
      maskColor3_zero_sum hc0 hcP hcQ rfl hd01 hd02 hd12 h001 h002 h110 h112 h220 h221 _ _ _ hu hv hw hsum
    fiber_cap := fun c => by
      have hfib := maskColor3_fiber_iff (mAll := mCtr + mP + mQ) rfl hd01 hd02 hd12
      rcases zmod3_cases c with rfl | rfl | rfl
      · convert checkCapSym_sound hc0 hCap0 using 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).1
      · convert checkCapSym_sound hcP hCap1 using 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).2.1
      · convert checkCapSym_sound hcQ hCap2 using 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).2.2
    card_0 := hLen0 ▸ card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := mCtr + mP + mQ) rfl hd01 hd02 hd12 v).1) hsCtr hmCtr hLt0
    card_1 := hLen1 ▸ card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := mCtr + mP + mQ) rfl hd01 hd02 hd12 v).2.1) hsP hmP hLt1
    card_2 := hLen2 ▸ card_maskColor3_fiber (fun v => (maskColor3_fiber_iff (mAll := mCtr + mP + mQ) rfl hd01 hd02 hd12 v).2.2) hsQ hmQ hLt2 }

def mkMarkedNonzeroFiberSpec
    {InF : Vec7 → Prop} (lIso lZ lPI lPC lPP lPQ lMI lMC lMP lMQ lAll : List ℕ)
    (mIso mZ mPI mPC mPP mPQ mMI mMC mMP mMQ mAll : ℕ)
    (hF_def : ∀ v, InF v ↔ bitAt mAll (encodeVec7 v).val = true)
    (hmAll_eq : mAll = mIso + (mZ + (mPI + (mPC + mPP + mPQ)) + (mMI + (mMC + mMP + mMQ))))
    (hcAll : ∀ x, bitAt mAll x = true → x ∈ lAll)
    (hcP : ∀ x, bitAt (mPI + (mPC + mPP + mPQ)) x = true → x ∈ lPI ++ (lPC ++ lPP ++ lPQ))
    (hcM : ∀ x, bitAt (mMI + (mMC + mMP + mMQ)) x = true → x ∈ lMI ++ (lMC ++ lMP ++ lMQ))
    (hsIso : isStrictSorted lIso = true) (hmIso : listPowSum lIso = mIso)
    (hsZ : isStrictSorted lZ = true) (hmZ : listPowSum lZ = mZ)
    (_hsPI : isStrictSorted lPI = true) (_hmPI : listPowSum lPI = mPI)
    (_hsPC : isStrictSorted lPC = true) (_hmPC : listPowSum lPC = mPC)
    (_hsPP : isStrictSorted lPP = true) (_hmPP : listPowSum lPP = mPP)
    (_hsPQ : isStrictSorted lPQ = true) (_hmPQ : listPowSum lPQ = mPQ)
    (_hsMI : isStrictSorted lMI = true) (_hmMI : listPowSum lMI = mMI)
    (_hsMC : isStrictSorted lMC = true) (_hmMC : listPowSum lMC = mMC)
    (_hsMP : isStrictSorted lMP = true) (_hmMP : listPowSum lMP = mMP)
    (_hsMQ : isStrictSorted lMQ = true) (_hmMQ : listPowSum lMQ = mMQ)
    (hIsoDisj : lIso.all (fun x => !bitAt (mZ + (mPI + (mPC + mPP + mPQ)) + (mMI + (mMC + mMP + mMQ))) x) = true)
    (hIsoChk : checkIso lIso lAll mAll = true) (hIsoLt : ∀ x ∈ lIso, x < 2187) (hIsoLen : lIso.length = 24)
    (hd01 : ∀ n, bitAt mZ n = true → bitAt (mPI + (mPC + mPP + mPQ)) n = false)
    (hd02 : ∀ n, bitAt mZ n = true → bitAt (mMI + (mMC + mMP + mMQ)) n = false)
    (hd12 : ∀ n, bitAt (mPI + (mPC + mPP + mPQ)) n = true → bitAt (mMI + (mMC + mMP + mMQ)) n = false)
    (h001 : checkNoDistinctThirdSym lZ (mPI + (mPC + mPP + mPQ)) = true)
    (h002 : checkNoDistinctThirdSym lZ (mMI + (mMC + mMP + mMQ)) = true)
    (h110 : checkNoDistinctThirdSym (lPI ++ (lPC ++ lPP ++ lPQ)) mZ = true)
    (h112 : checkNoDistinctThirdSym (lPI ++ (lPC ++ lPP ++ lPQ)) (mMI + (mMC + mMP + mMQ)) = true)
    (h220 : checkNoDistinctThirdSym (lMI ++ (lMC ++ lMP ++ lMQ)) mZ = true)
    (h221 : checkNoDistinctThirdSym (lMI ++ (lMC ++ lMP ++ lMQ)) (mPI + (mPC + mPP + mPQ)) = true)
    (hCapZ : checkNoDistinctThirdSym lZ mZ = true) (hLtZ : ∀ x ∈ lZ, x < 2187) (hLenZ : lZ.length = 1)
    (hStarP : StarFiberSpec (fun v => bitAt (mZ + (mPI + (mPC + mPP + mPQ)) + (mMI + (mMC + mMP + mMQ))) (encodeVec7 v).val = true ∧
      maskColor3 (mPI + (mPC + mPP + mPQ)) (mMI + (mMC + mMP + mMQ)) v = 1))
    (hStarM : StarFiberSpec (fun v => bitAt (mZ + (mPI + (mPC + mPP + mPQ)) + (mMI + (mMC + mMP + mMQ))) (encodeVec7 v).val = true ∧
      maskColor3 (mPI + (mPC + mPP + mPQ)) (mMI + (mMC + mMP + mMQ)) v = 2)) :
    MarkedNonzeroFiberSpec InF :=
  let mP := mPI + (mPC + mPP + mPQ); let mM := mMI + (mMC + mMP + mMQ); let mRest := mZ + mP + mM
  have hcIso := cover_of_sorted_pow hsIso hmIso; have hcZ := cover_of_sorted_pow hsZ hmZ
  have hIsoDisj' := disj_of_cover_check hcIso hIsoDisj
  have hfib := maskColor3_fiber_iff (mAll := mRest) rfl hd01 hd02 hd12
  { InIso := fun v => bitAt mIso (encodeVec7 v).val = true
    InRest := fun v => bitAt mRest (encodeVec7 v).val = true
    decIso := inferInstance
    decRest := inferInstance
    iso_sub := fun hv => (hF_def _).2 (by rw [hmAll_eq, bitAt_add_of_disj hIsoDisj', hv, Bool.true_or])
    rest_sub := fun hv => (hF_def _).2 (by rw [hmAll_eq, bitAt_add_of_disj hIsoDisj', hv, Bool.or_true])
    disj := fun _ ⟨h1, h2⟩ => Bool.false_ne_true ((hIsoDisj' _ h1).symm.trans h2)
    isolated := fun he hu hv hsum => checkIso_sound hcIso hcAll hIsoChk _ _ _ he ((hF_def _).1 hu) ((hF_def _).1 hv) hsum
    card_iso := by rw [card_filter_bitAt mIso lIso hsIso hmIso hIsoLt, hIsoLen]
    psi := maskColor3 mP mM
    psi_zero_sum := fun hu hv hw hsum =>
      maskColor3_zero_sum hcZ hcP hcM rfl hd01 hd02 hd12 h001 h002 h110 h112 h220 h221 _ _ _ hu hv hw hsum
    zero_cap := by convert checkCapSym_sound hcZ hCapZ using 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hfib v).1
    card_zero := hLenZ ▸ card_maskColor3_fiber (fun v => (hfib v).1) hsZ hmZ hLtZ
    starP := hStarP
    starM := hStarM }

def mPFiberSpec : MarkedNonzeroFiberSpec InMP :=
  have hfib := maskColor3_fiber_iff (mAll := maskMPRest) rfl mP_d01 mP_d02 mP_d12
  mkMarkedNonzeroFiberSpec mPIsoList mPZ2List mPsPIsoList mPsPCtrList mPsPPList mPsPQList
    mPsMIsoList mPsMCtrList mPsMPList mPsMQList mPList
    maskMPIso maskMPZ2 maskMPsPIso maskMPsPCtr maskMPsPP maskMPsPQ
    maskMPsMIso maskMPsMCtr maskMPsMP maskMPsMQ maskMP
    (fun _ => Iff.rfl) rfl cov_mP cov_mPsP cov_mPsM
    sorted_mPIsoList powSum_mPIsoList sorted_mPZ2List powSum_mPZ2List
    sorted_mPsPIsoList powSum_mPsPIsoList sorted_mPsPCtrList powSum_mPsPCtrList
    sorted_mPsPPList powSum_mPsPPList sorted_mPsPQList powSum_mPsPQList
    sorted_mPsMIsoList powSum_mPsMIsoList sorted_mPsMCtrList powSum_mPsMCtrList
    sorted_mPsMPList powSum_mPsMPList sorted_mPsMQList powSum_mPsMQList
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    mP_d01 mP_d02 mP_d12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (mkStarFiberSpec mPsPIsoList mPsPCtrList mPsPPList mPsPQList maskMPsPIso maskMPsPCtr maskMPsPP maskMPsPQ
      (fun v => (hfib v).2.1) sorted_mPsPIsoList powSum_mPsPIsoList sorted_mPsPCtrList powSum_mPsPCtrList
      sorted_mPsPPList powSum_mPsPPList sorted_mPsPQList powSum_mPsPQList (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) rfl)
    (mkStarFiberSpec mPsMIsoList mPsMCtrList mPsMPList mPsMQList maskMPsMIso maskMPsMCtr maskMPsMP maskMPsMQ
      (fun v => (hfib v).2.2) sorted_mPsMIsoList powSum_mPsMIsoList sorted_mPsMCtrList powSum_mPsMCtrList
      sorted_mPsMPList powSum_mPsMPList sorted_mPsMQList powSum_mPsMQList (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) rfl)

def mMFiberSpec : MarkedNonzeroFiberSpec InMM :=
  have hfib := maskColor3_fiber_iff (mAll := maskMMRest) rfl mM_d01 mM_d02 mM_d12
  mkMarkedNonzeroFiberSpec mMIsoList mMZ2List mMsPIsoList mMsPCtrList mMsPPList mMsPQList
    mMsMIsoList mMsMCtrList mMsMPList mMsMQList mMList
    maskMMIso maskMMZ2 maskMMsPIso maskMMsPCtr maskMMsPP maskMMsPQ
    maskMMsMIso maskMMsMCtr maskMMsMP maskMMsMQ maskMM
    (fun _ => Iff.rfl) rfl cov_mM cov_mMsP cov_mMsM
    sorted_mMIsoList powSum_mMIsoList sorted_mMZ2List powSum_mMZ2List
    sorted_mMsPIsoList powSum_mMsPIsoList sorted_mMsPCtrList powSum_mMsPCtrList
    sorted_mMsPPList powSum_mMsPPList sorted_mMsPQList powSum_mMsPQList
    sorted_mMsMIsoList powSum_mMsMIsoList sorted_mMsMCtrList powSum_mMsMCtrList
    sorted_mMsMPList powSum_mMsMPList sorted_mMsMQList powSum_mMsMQList
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    mM_d01 mM_d02 mM_d12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (mkStarFiberSpec mMsPIsoList mMsPCtrList mMsPPList mMsPQList maskMMsPIso maskMMsPCtr maskMMsPP maskMMsPQ
      (fun v => (hfib v).2.1) sorted_mMsPIsoList powSum_mMsPIsoList sorted_mMsPCtrList powSum_mMsPCtrList
      sorted_mMsPPList powSum_mMsPPList sorted_mMsPQList powSum_mMsPQList (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) rfl)
    (mkStarFiberSpec mMsMIsoList mMsMCtrList mMsMPList mMsMQList maskMMsMIso maskMMsMCtr maskMMsMP maskMMsMQ
      (fun v => (hfib v).2.2) sorted_mMsMIsoList powSum_mMsMIsoList sorted_mMsMCtrList powSum_mMsMCtrList
      sorted_mMsMPList powSum_mMsMPList sorted_mMsMQList powSum_mMsMQList (by decide +kernel) (by decide +kernel)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) rfl)

end

end C4aCapSet
