module

public import CapSetLowerBound.BinGLAndJacobi
public import CapSetLowerBound.WindowDPAndMatching

/-!
# Schur-Complement Counting and Universal q-Pochhammer Lower Bound

Establishes column-permutation invariance (`permColsGL`), the block-Schur bijection
for contiguous pivot profiles (`card_contiguous_pivot`), and the universal pointwise
lower bound `contiguous_pivot_prob_ge` (`B_pointwise ≥ 28878809 / 10^8`).
-/

@[expose] public section

namespace C4aCapSet

section
open scoped Matrix

def permColsGL {b : ℕ} (σ : Equiv.Perm (Fin b)) (V : BinGL b) : BinGL b :=
  ⟨Matrix.of fun r c => V.1 r (σ c), fun x y h => by
    have hx : V.1.mulVec (fun c => x (σ.symm c)) = V.1.mulVec (fun c => y (σ.symm c)) := by
      funext r; have hr := congrFun h r; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hr ⊢
      rw [← Equiv.sum_comp σ (fun c => V.1 r c * x (σ.symm c)),
          ← Equiv.sum_comp σ (fun c => V.1 r c * y (σ.symm c))]
      simpa using hr
    have hxy := V.2 hx; funext c; simpa using congrFun hxy (σ c)⟩

lemma colSpan_permColsGL {b : ℕ} (σ : Equiv.Perm (Fin b)) (V : BinGL b) (X : Finset (Fin b)) :
    colSpan (permColsGL σ V).1 (X.image σ.symm) = colSpan V.1 X := by
  ext v; rw [mem_colSpan_iff, mem_colSpan_iff]; constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨fun c => x (σ.symm c), fun c hc => hx _ (fun hm => by
      rcases Finset.mem_image.1 hm with ⟨c', hc', heq⟩; exact hc ((σ.symm.injective heq) ▸ hc')), funext fun r => ?_⟩
    simp only [Matrix.mulVec, dotProduct, permColsGL, Matrix.of_apply]
    rw [← Equiv.sum_comp σ (fun c => V.1 r c * x (σ.symm c))]; simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun c => x (σ c), fun c hc => hx _ (fun hm => hc (Finset.mem_image.2 ⟨σ c, hm, by simp⟩)),
      funext fun r => Equiv.sum_comp σ (fun c => V.1 r c * x c)⟩

private lemma card_contiguous_pivot_perm {b : ℕ} (X : Finset (Fin b)) :
    letI := Classical.decPred (fun V : BinGL b => pivotRows (colSpan V.1 X) = prefixSet b X.card)
    letI := Classical.decPred (fun V : BinGL b => pivotRows (colSpan V.1 (prefixSet b X.card)) = prefixSet b X.card)
    Fintype.card {V : BinGL b // pivotRows (colSpan V.1 X) = prefixSet b X.card} =
      Fintype.card {V : BinGL b // pivotRows (colSpan V.1 (prefixSet b X.card)) = prefixSet b X.card} := by
  classical
  set k := X.card; have hk : k ≤ b := by simpa [k] using Finset.card_le_univ X
  have hcard_eq : (prefixSet b k).card = X.card := card_prefixSet hk
  let e1 : {c : Fin b // c ∈ prefixSet b k} ≃ {c : Fin b // c ∈ X} := Fintype.equivOfCardEq (by simp [hcard_eq])
  let e2 : {c : Fin b // c ∈ (prefixSet b k)ᶜ} ≃ {c : Fin b // c ∈ Xᶜ} := Fintype.equivOfCardEq (by simp [hcard_eq])
  let σ : Equiv.Perm (Fin b) :=
    { toFun := fun c => if hc : c ∈ prefixSet b k then (e1 ⟨c, hc⟩).1 else (e2 ⟨c, Finset.mem_compl.2 hc⟩).1
      invFun := fun c => if hc : c ∈ X then (e1.symm ⟨c, hc⟩).1 else (e2.symm ⟨c, Finset.mem_compl.2 hc⟩).1
      left_inv := fun c => by
        by_cases hc : c ∈ prefixSet b k
        · simp only [hc, ↓reduceDIte, (e1 ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnotX := Finset.mem_compl.1 (e2 ⟨c, Finset.mem_compl.2 hc⟩).2
          simp only [hc, ↓reduceDIte, hnotX, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun c => by
        by_cases hc : c ∈ X
        · simp only [hc, ↓reduceDIte, (e1.symm ⟨c, hc⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · have hnotP := Finset.mem_compl.1 (e2.symm ⟨c, Finset.mem_compl.2 hc⟩).2
          simp only [hc, ↓reduceDIte, hnotP, Subtype.coe_eta, Equiv.apply_symm_apply] }
  have himg : X.image σ.symm = prefixSet b k := by
    ext c; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, he⟩ => by subst he; simp [σ, hx], fun hc => ⟨σ c, by simp [σ, hc], by simp⟩⟩
  let ePerm : {V : BinGL b // pivotRows (colSpan V.1 X) = prefixSet b k} ≃
      {V : BinGL b // pivotRows (colSpan V.1 (prefixSet b k)) = prefixSet b k} :=
    { toFun := fun ⟨V, hV⟩ => ⟨permColsGL σ V, by conv_lhs => rw [← himg, colSpan_permColsGL]; exact hV⟩
      invFun := fun ⟨W, hW⟩ => ⟨permColsGL σ.symm W, by
        have hcancel : permColsGL σ (permColsGL σ.symm W) = W := Subtype.ext (by ext r c; simp [permColsGL])
        have hW' : pivotRows (colSpan (permColsGL σ (permColsGL σ.symm W)).1 (X.image σ.symm)) = prefixSet b k := by
          rw [hcancel, himg]; exact hW
        rwa [colSpan_permColsGL] at hW'⟩
      left_inv := fun ⟨V, _⟩ => Subtype.ext (Subtype.ext (by ext r c; simp [permColsGL]))
      right_inv := fun ⟨W, _⟩ => Subtype.ext (Subtype.ext (by ext r c; simp [permColsGL])) }
  convert Fintype.card_congr ePerm

private def schurIL {b k : ℕ} (hk : k ≤ b) (i : Fin k) : Fin b := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
private def schurIR {b k : ℕ} (j : Fin (b - k)) : Fin b := ⟨k + j.val, by omega⟩

private def schurMkMat {b k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (B : Matrix (Fin k) (Fin (b - k)) (ZMod 2)) (C : Matrix (Fin (b - k)) (Fin k) (ZMod 2))
    (D : Matrix (Fin (b - k)) (Fin (b - k)) (ZMod 2)) : Matrix (Fin b) (Fin b) (ZMod 2) :=
  Matrix.of fun r c =>
    if hr : r.val < k then
      if hc : c.val < k then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else B ⟨r.val, hr⟩ ⟨c.val - k, by omega⟩
    else
      if hc : c.val < k then C ⟨r.val - k, by omega⟩ ⟨c.val, hc⟩ else D ⟨r.val - k, by omega⟩ ⟨c.val - k, by omega⟩

private def schurSplitX {b k : ℕ} (hk : k ≤ b) (x : Fin b → ZMod 2) : (Fin k → ZMod 2) × (Fin (b - k) → ZMod 2) :=
  (fun i => x (schurIL hk i), fun j => x (schurIR j))

private lemma schurMul_block {b k : ℕ} (hk : k ≤ b) (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (B : Matrix (Fin k) (Fin (b - k)) (ZMod 2)) (C : Matrix (Fin (b - k)) (Fin k) (ZMod 2))
    (D : Matrix (Fin (b - k)) (Fin (b - k)) (ZMod 2)) (x : Fin b → ZMod 2) :
    (∀ i : Fin k, (schurMkMat A B C D).mulVec x (schurIL hk i) =
      A.mulVec (schurSplitX hk x).1 i + B.mulVec (schurSplitX hk x).2 i) ∧
    (∀ j : Fin (b - k), (schurMkMat A B C D).mulVec x (schurIR j) =
      C.mulVec (schurSplitX hk x).1 j + D.mulVec (schurSplitX hk x).2 j) := by
  have hsplit_sum : ∀ f : Fin b → ZMod 2, (∑ c : Fin b, f c) = (∑ i : Fin k, f (schurIL hk i)) + ∑ j : Fin (b - k), f (schurIR j) := by
    intro f; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin b => c.val < k)]; congr 1
    · exact (Finset.sum_bij (fun i _ => schurIL hk i) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa [schurIL] using congrArg Fin.val h))
        (fun c hc => ⟨⟨c.val, (Finset.mem_filter.1 hc).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).symm
    · exact (Finset.sum_bij (fun j _ => schurIR j) (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [schurIR]⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [schurIR] at this; omega))
        (fun c hc => ⟨⟨c.val - k, by have := (Finset.mem_filter.1 hc).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.1 hc).2; simp [schurIR]; omega)⟩) (fun _ _ => rfl)).symm
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]; rw [hsplit_sum]; congr 1
    · exact Finset.sum_congr rfl fun _ _ => by simp [schurMkMat, schurIL, schurSplitX]
    · exact Finset.sum_congr rfl fun j _ => by simp [schurMkMat, schurIL, schurIR, show ¬(k + j.val < k) by omega, show k + j.val - k = j.val by omega, schurSplitX]
  · simp only [Matrix.mulVec, dotProduct]; rw [hsplit_sum]
    have hnotj : ¬(k + j.val < k) := by omega
    have hsubj : k + j.val - k = j.val := by omega
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by simp [schurMkMat, schurIL, schurIR, hnotj, hsubj, schurSplitX]
    · exact Finset.sum_congr rfl fun c _ => by simp [schurMkMat, schurIR, hnotj, hsubj, show ¬(k + c.val < k) by omega, show k + c.val - k = c.val by omega, schurSplitX]

private def schurGetA {b k : ℕ} (hk : k ≤ b) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => M (schurIL hk i) (schurIL hk j)
private def schurGetB {b k : ℕ} (hk : k ≤ b) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Matrix (Fin k) (Fin (b - k)) (ZMod 2) :=
  Matrix.of fun i j => M (schurIL hk i) (schurIR j)
private def schurGetC {b k : ℕ} (hk : k ≤ b) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Matrix (Fin (b - k)) (Fin k) (ZMod 2) :=
  Matrix.of fun i j => M (schurIR i) (schurIL hk j)
private def schurGetD {b k : ℕ} (M : Matrix (Fin b) (Fin b) (ZMod 2)) : Matrix (Fin (b - k)) (Fin (b - k)) (ZMod 2) :=
  Matrix.of fun i j => M (schurIR i) (schurIR j)

private lemma schurRecons {b k : ℕ} (hk : k ≤ b) (M : Matrix (Fin b) (Fin b) (ZMod 2)) :
    schurMkMat (schurGetA hk M) (schurGetB hk M) (schurGetC hk M) (schurGetD M) = M := by
  ext r c; unfold schurMkMat schurGetA schurGetB schurGetC schurGetD; simp only [Matrix.of_apply]
  split_ifs <;> congr 1 <;> exact Fin.ext (by dsimp [schurIL, schurIR]; omega)

private noncomputable def schurEquiv {b k : ℕ} (hk : k ≤ b) :
    (BinGL k × Matrix (Fin k) (Fin (b - k)) (ZMod 2) ×
      Matrix (Fin (b - k)) (Fin k) (ZMod 2) × BinGL (b - k)) ≃
    {V : BinGL b // pivotRows (colSpan V.1 (prefixSet b k)) = prefixSet b k} :=
  { toFun := fun ⟨A, B, C, S⟩ =>
      let D := S.1 + C * invMat A * B
      let M := schurMkMat A.1 B C D
      have hMinj : Function.Injective M.mulVec := fun x y hxy => by
        have h0 : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
        have ⟨hTop, hBot⟩ := schurMul_block hk A.1 B C D (x - y)
        have h1 : A.1.mulVec (schurSplitX hk (x - y)).1 + B.mulVec (schurSplitX hk (x - y)).2 = 0 := funext fun i => by
          simp only [Pi.add_apply, Pi.zero_apply]; rw [← hTop i, h0]; rfl
        have h2 : C.mulVec (schurSplitX hk (x - y)).1 + D.mulVec (schurSplitX hk (x - y)).2 = 0 := funext fun j => by
          simp only [Pi.add_apply, Pi.zero_apply]; rw [← hBot j, h0]; rfl
        have hx1 : (schurSplitX hk (x - y)).1 = (invMat A).mulVec (B.mulVec (schurSplitX hk (x - y)).2) := by
          have heq : A.1.mulVec (schurSplitX hk (x - y)).1 = B.mulVec (schurSplitX hk (x - y)).2 :=
            funext fun i => CharTwo.add_eq_zero.1 (congrFun h1 i)
          have hinv := congrArg (invMat A).mulVec heq; rwa [invMat_mulVec] at hinv
        have hS0 : S.1.mulVec (schurSplitX hk (x - y)).2 = 0 := by
          rw [hx1] at h2
          have hD : D.mulVec (schurSplitX hk (x - y)).2 =
              S.1.mulVec (schurSplitX hk (x - y)).2 + C.mulVec ((invMat A).mulVec (B.mulVec (schurSplitX hk (x - y)).2)) := by
            simp only [D, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
          rw [hD] at h2; funext j; have hj := congrFun h2 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
          have hcancel : C.mulVec ((invMat A).mulVec (B.mulVec (schurSplitX hk (x - y)).2)) j +
              (S.1.mulVec (schurSplitX hk (x - y)).2 j +
                C.mulVec ((invMat A).mulVec (B.mulVec (schurSplitX hk (x - y)).2)) j) =
              S.1.mulVec (schurSplitX hk (x - y)).2 j := by rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
          exact hcancel.symm.trans hj
        have hy2 : (schurSplitX hk (x - y)).2 = 0 := S.2 (hS0.trans (Eq.symm (Matrix.mulVec_zero S.1)))
        have hy1 : (schurSplitX hk (x - y)).1 = 0 := by rw [hx1, hy2, Matrix.mulVec_zero, Matrix.mulVec_zero]
        funext r; by_cases hr : r.val < k
        · exact sub_eq_zero.1 (congrFun hy1 ⟨r.val, hr⟩)
        · exact sub_eq_zero.1 (by
            have hr' : schurIR (b := b) (k := k) ⟨r.val - k, by omega⟩ = r := Fin.ext (by simp [schurIR]; omega)
            simpa [schurSplitX, hr'] using congrFun hy2 ⟨r.val - k, by omega⟩)
      have hPiv : pivotRows (colSpan M (prefixSet b k)) = prefixSet b k := by
        have hcP := card_prefixSet hk
        have h1 : pivotRows (colSpan M (prefixSet b k)) = prefixSet b (prefixSet b k).card := by
          rw [pivotRows_eq_prefixSet_iff ⟨M, hMinj⟩ (prefixSet b k), hcP]
          intro v hv hlt; rcases (mem_colSpan_iff M (prefixSet b k) v).1 hv with ⟨x, hx, rfl⟩
          have hx2 : (schurSplitX hk x).2 = 0 := funext fun j => hx _ (by simp [prefixSet, schurIR])
          have hA0 : A.1.mulVec (schurSplitX hk x).1 = 0 := funext fun i => by
            have hi := (schurMul_block hk A.1 B C D x).1 i
            rw [hx2, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hi; rw [← hi]; exact hlt (schurIL hk i) i.isLt
          have hx1 := A.2 (hA0.trans (Eq.symm (Matrix.mulVec_zero A.1)))
          have hx0 : x = 0 := funext fun r => by
            by_cases hr : r.val < k
            · simpa [schurSplitX, schurIL] using congrFun hx1 ⟨r.val, hr⟩
            · have hr' : schurIR (b := b) (k := k) ⟨r.val - k, by omega⟩ = r := Fin.ext (by simp [schurIR]; omega)
              simpa [schurSplitX, hr'] using congrFun hx2 ⟨r.val - k, by omega⟩
          rw [hx0, Matrix.mulVec_zero]
        rwa [hcP] at h1
      ⟨⟨M, hMinj⟩, hPiv⟩
    invFun := fun ⟨V, hV⟩ =>
      let A0 := schurGetA hk V.1; let B0 := schurGetB hk V.1; let C0 := schurGetC hk V.1; let D0 := schurGetD V.1
      have hAinj : Function.Injective A0.mulVec := fun x y hxy => by
        let z : Fin b → ZMod 2 := fun c => if hc : c.val < k then (x - y) ⟨c.val, hc⟩ else 0
        have hz_mem : V.1.mulVec z ∈ colSpan V.1 (prefixSet b k) :=
          (mem_colSpan_iff V.1 (prefixSet b k) _).2 ⟨z, fun c hc => by simp [z, prefixSet] at hc ⊢; omega, rfl⟩
        have hz_top : ∀ r : Fin b, r.val < k → V.1.mulVec z r = 0 := fun r hr => by
          have hT := (schurMul_block hk A0 B0 C0 D0 z).1 ⟨r.val, hr⟩
          rw [schurRecons hk V.1] at hT
          change V.1.mulVec z r = _ at hT; rw [hT]
          have hz1 : (schurSplitX hk z).1 = x - y := funext fun i => by simp [schurSplitX, z, schurIL]
          have hz2 : (schurSplitX hk z).2 = 0 := funext fun j => by simp [schurSplitX, z, schurIR]
          rw [hz1, hz2, Matrix.mulVec_zero, Pi.zero_apply, add_zero, Matrix.mulVec_sub, hxy, sub_self]; rfl
        have hcP := card_prefixSet hk
        have hvz : V.1.mulVec z = 0 :=
          (pivotRows_eq_prefixSet_iff V (prefixSet b k)).1 (by rw [hcP]; exact hV) _ hz_mem (by rw [hcP]; exact hz_top)
        have hz0 := V.2 (hvz.trans (Eq.symm (Matrix.mulVec_zero V.1)))
        funext i; exact sub_eq_zero.1 (by simpa [z, schurIL] using congrFun hz0 (schurIL hk i))
      let A : BinGL k := ⟨A0, hAinj⟩
      let S0 : Matrix (Fin (b - k)) (Fin (b - k)) (ZMod 2) := D0 + C0 * invMat A * B0
      have hSinj : Function.Injective S0.mulVec := fun x y hxy => by
        have hS0 : S0.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
        let u := (invMat A).mulVec (B0.mulVec (x - y))
        let z : Fin b → ZMod 2 := fun c => if hc : c.val < k then u ⟨c.val, hc⟩ else (x - y) ⟨c.val - k, by omega⟩
        have hz1 : (schurSplitX hk z).1 = u := funext fun i => by simp [schurSplitX, z, schurIL]
        have hz2 : (schurSplitX hk z).2 = x - y := funext fun j => by
          simp [schurSplitX, z, schurIR]
        have hVz : V.1.mulVec z = 0 := by
          have ⟨hTop, hBot⟩ := schurMul_block hk A0 B0 C0 D0 z; rw [schurRecons hk V.1] at hTop hBot
          funext r; by_cases hr : r.val < k
          · have ht := hTop ⟨r.val, hr⟩; change V.1.mulVec z r = _ at ht; rw [ht, hz1, hz2]
            change (A.1.mulVec ((invMat A).mulVec (B0.mulVec (x - y))) + B0.mulVec (x - y)) ⟨r.val, hr⟩ = 0
            rw [mulVec_invMat]; exact CharTwo.add_self_eq_zero _
          · have hb := hBot ⟨r.val - k, by omega⟩
            have hr' : schurIR (b := b) (k := k) ⟨r.val - k, by omega⟩ = r := Fin.ext (by simp [schurIR]; omega)
            rw [hr'] at hb; rw [hb, hz1, hz2]
            have hS0' := congrFun hS0 ⟨r.val - k, by omega⟩
            simp only [S0, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.zero_apply] at hS0'
            rwa [add_comm]
        have hz0 := V.2 (hVz.trans (Eq.symm (Matrix.mulVec_zero V.1)))
        funext j; exact sub_eq_zero.1 ((congrFun hz2 j).symm.trans (congrFun hz0 (schurIR j)))
      ⟨A, B0, C0, ⟨S0, hSinj⟩⟩
    left_inv := fun ⟨A, B, C, S⟩ => by
      let M := schurMkMat A.1 B C (S.1 + C * invMat A * B)
      have hAeq : schurGetA hk M = A.1 := by ext i j; simp [M, schurGetA, schurMkMat, schurIL]
      have hBeq : schurGetB hk M = B := by ext i j; simp [M, schurGetB, schurMkMat, schurIL, schurIR]
      have hCeq : schurGetC hk M = C := by ext i j; simp [M, schurGetC, schurMkMat, schurIL, schurIR]
      have hDeq : schurGetD M = S.1 + C * invMat A * B := by
        ext i j; simp [M, schurGetD, schurMkMat, schurIR]
      refine Prod.ext (Subtype.ext hAeq) (Prod.ext hBeq (Prod.ext hCeq (Subtype.ext ?_)))
      refine (congrArg₂ HAdd.hAdd hDeq (congrArg₂ HMul.hMul (congrArg₂ HMul.hMul hCeq (congrArg invMat (Subtype.ext hAeq))) hBeq)).trans ?_
      ext i j; simp only [Matrix.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    right_inv := fun ⟨V, _⟩ => Subtype.ext (Subtype.ext (by
      refine (congrArg (schurMkMat (schurGetA hk V.1) (schurGetB hk V.1) (schurGetC hk V.1)) ?_).trans (schurRecons hk V.1)
      ext i j; simp only [Matrix.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])) }

theorem card_contiguous_pivot {b : ℕ} (X : Finset (Fin b)) :
    letI := Classical.decPred (fun V : BinGL b => pivotRows (colSpan V.1 X) = prefixSet b X.card)
    Fintype.card {V : BinGL b // pivotRows (colSpan V.1 X) = prefixSet b X.card} =
      fullRankCount X.card X.card * fullRankCount (b - X.card) (b - X.card) * 2 ^ (2 * X.card * (b - X.card)) := by
  classical
  set k := X.card; have hk : k ≤ b := by simpa [k] using Finset.card_le_univ X
  rw [card_contiguous_pivot_perm X]
  trans Fintype.card (BinGL k × Matrix (Fin k) (Fin (b - k)) (ZMod 2) × Matrix (Fin (b - k)) (Fin k) (ZMod 2) × BinGL (b - k))
  · convert Fintype.card_congr (schurEquiv hk).symm
  simp only [Fintype.card_prod, card_binGL]
  have hmat1 : Fintype.card (Matrix (Fin k) (Fin (b - k)) (ZMod 2)) = 2 ^ (k * (b - k)) := by
    rw [← Fintype.card_congr Matrix.of]; simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]
  have hmat2 : Fintype.card (Matrix (Fin (b - k)) (Fin k) (ZMod 2)) = 2 ^ (k * (b - k)) := by
    rw [← Fintype.card_congr Matrix.of]; simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  rw [hmat1, hmat2]
  have hpow : 2 ^ (k * (b - k)) * 2 ^ (k * (b - k)) = 2 ^ (2 * k * (b - k)) := by rw [← pow_add]; congr 1; ring
  calc fullRankCount k k * (2 ^ (k * (b - k)) * (2 ^ (k * (b - k)) * fullRankCount (b - k) (b - k)))
      = fullRankCount k k * fullRankCount (b - k) (b - k) * (2 ^ (k * (b - k)) * 2 ^ (k * (b - k))) := by ring
    _ = fullRankCount k k * fullRankCount (b - k) (b - k) * 2 ^ (2 * k * (b - k)) := by rw [hpow]

noncomputable def qPoch (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - (2 : ℝ)⁻¹ ^ (j + 1))

lemma qPoch_pos (n : ℕ) : 0 < qPoch n := Finset.prod_pos fun j _ => by
  have h1 : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ := by
    rw [pow_succ']
    calc (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
      _ = (2 : ℝ)⁻¹ := mul_one _
  linarith

lemma qPoch_anti {m n : ℕ} (h : m ≤ n) : qPoch n ≤ qPoch m := by
  induction h with
  | refl => exact le_refl _
  | @step r _ ih =>
    unfold qPoch at ih ⊢; rw [Finset.prod_range_succ]
    have hle1 : 1 - (2 : ℝ)⁻¹ ^ (r + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hle1 (qPoch_pos r).le) (by simpa using ih)

lemma fullRankCount_real (n : ℕ) : (fullRankCount n n : ℝ) = (2 : ℝ) ^ (n * n) * qPoch n := by
  unfold fullRankCount qPoch
  have h1 : (∏ j : Fin n, ((2 ^ n - 2 ^ j.val : ℕ) : ℝ)) = ∏ j ∈ Finset.range n, ((2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ (n - j))) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j => (2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ (n - j)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) j.isLt.le)]; push_cast
    have hpow : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n - j.val) = (2 : ℝ) ^ j.val := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add]; congr 1; omega
    linarith
  have h2 : (∏ j ∈ Finset.range n, ((2 : ℝ) ^ n * (1 - (2 : ℝ)⁻¹ ^ (n - j)))) =
      (2 : ℝ) ^ (n * n) * ∏ j ∈ Finset.range n, (1 - (2 : ℝ)⁻¹ ^ (n - j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  have h3 : (∏ j ∈ Finset.range n, (1 - (2 : ℝ)⁻¹ ^ (n - j))) = ∏ j ∈ Finset.range n, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := by
    refine Finset.prod_bij (fun j _ => n - 1 - j) (fun j hj => by simp only [Finset.mem_range] at hj ⊢; omega)
      (fun a ha b hb hab => by simp only [Finset.mem_range] at ha hb; omega)
      (fun y hy => by simp only [Finset.mem_range] at hy; exact ⟨n - 1 - y, Finset.mem_range.2 (by omega), by omega⟩)
      (fun j hj => by simp only [Finset.mem_range] at hj; congr 3; omega)
  rw [Nat.cast_prod, h1, h2, h3]

lemma qPoch_lower_all (n : ℕ) : qPoch 20 * (1 - (2 : ℝ)⁻¹ ^ 20) ≤ qPoch n := by
  by_cases hn : n ≤ 20
  · exact le_trans (mul_le_mul_of_nonneg_left (by norm_num : 1 - (2 : ℝ)⁻¹ ^ 20 ≤ 1) (qPoch_pos 20).le) (by simpa using qPoch_anti hn)
  · suffices ∀ m : ℕ, qPoch 20 * (1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + m)) ≤ qPoch (20 + m) by
      have h := this (n - 20); rw [show 20 + (n - 20) = n by omega] at h
      have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (qPoch_pos 20).le) h
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsucc : qPoch (20 + (m + 1)) = qPoch (20 + m) * (1 - (2 : ℝ)⁻¹ ^ (20 + m + 1)) := by
        unfold qPoch; rw [show 20 + (m + 1) = (20 + m) + 1 by omega, Finset.prod_range_succ]
      rw [hsucc]
      have hfac_nn : (0 : ℝ) ≤ 1 - (2 : ℝ)⁻¹ ^ (20 + m + 1) := by have : (2 : ℝ)⁻¹ ^ (20 + m + 1) ≤ (1 : ℝ) := pow_le_one₀ (by positivity) (by norm_num); linarith
      have halg : (1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + (m + 1))) ≤
          (1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + m)) * (1 - (2 : ℝ)⁻¹ ^ (20 + m + 1)) := by
        rw [show 20 + (m + 1) = 20 + m + 1 by omega]
        have hhalf : (2 : ℝ)⁻¹ ^ (20 + m) = 2 * (2 : ℝ)⁻¹ ^ (20 + m + 1) := by rw [pow_succ]; ring
        have hlt : (2 : ℝ)⁻¹ ^ (20 + m) ≤ (2 : ℝ)⁻¹ ^ 20 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (20 + m + 1) := by positivity
        nlinarith
      calc qPoch 20 * (1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + (m + 1)))
          ≤ qPoch 20 * ((1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + m)) * (1 - (2 : ℝ)⁻¹ ^ (20 + m + 1))) :=
            mul_le_mul_of_nonneg_left halg (qPoch_pos 20).le
        _ = (qPoch 20 * (1 - (2 : ℝ)⁻¹ ^ 20 + (2 : ℝ)⁻¹ ^ (20 + m))) * (1 - (2 : ℝ)⁻¹ ^ (20 + m + 1)) := by ring
        _ ≤ qPoch (20 + m) * (1 - (2 : ℝ)⁻¹ ^ (20 + m + 1)) := mul_le_mul_of_nonneg_right ih hfac_nn

lemma qPoch_20_bound : (28878809 : ℝ) / 100000000 ≤ qPoch 20 * (1 - (2 : ℝ)⁻¹ ^ 20) := by
  unfold qPoch
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
  norm_num

theorem contiguous_pivot_prob_ge {b : ℕ} (X : Finset (Fin b)) :
    letI := Classical.decPred (fun V : BinGL b => pivotRows (colSpan V.1 X) = prefixSet b X.card)
    (28878809 : ℝ) / 100000000 * (Fintype.card (BinGL b) : ℝ) ≤
      (Fintype.card {V : BinGL b // pivotRows (colSpan V.1 X) = prefixSet b X.card} : ℝ) := by
  classical
  set k := X.card; have hk : k ≤ b := by simpa [k] using Finset.card_le_univ X
  rw [card_contiguous_pivot X, card_binGL]; push_cast; rw [fullRankCount_real k, fullRankCount_real (b - k), fullRankCount_real b]
  have hpow : (2 : ℝ) ^ (k * k) * (2 : ℝ) ^ ((b - k) * (b - k)) * (2 : ℝ) ^ (2 * k * (b - k)) = (2 : ℝ) ^ (b * b) := by
    rw [← pow_add, ← pow_add, show k * k + (b - k) * (b - k) + 2 * k * (b - k) = b * b by zify [hk]; ring]
  have hprod_ge : (28878809 : ℝ) / 100000000 * qPoch b ≤ qPoch k * qPoch (b - k) := by
    calc (28878809 : ℝ) / 100000000 * qPoch b ≤ qPoch k * qPoch b := mul_le_mul_of_nonneg_right (le_trans qPoch_20_bound (qPoch_lower_all k)) (qPoch_pos b).le
      _ ≤ qPoch k * qPoch (b - k) := mul_le_mul_of_nonneg_left (qPoch_anti (Nat.sub_le b k)) (qPoch_pos k).le
  calc (28878809 : ℝ) / 100000000 * ((2 : ℝ) ^ (b * b) * qPoch b)
      = (2 : ℝ) ^ (b * b) * ((28878809 : ℝ) / 100000000 * qPoch b) := by ring
    _ ≤ (2 : ℝ) ^ (b * b) * (qPoch k * qPoch (b - k)) := mul_le_mul_of_nonneg_left hprod_ge (by positivity)
    _ = ((2 : ℝ) ^ (k * k) * qPoch k) * ((2 : ℝ) ^ ((b - k) * (b - k)) * qPoch (b - k)) * (2 : ℝ) ^ (2 * k * (b - k)) := by rw [← hpow]; ring

end

end C4aCapSet
