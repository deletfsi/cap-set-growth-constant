module
public import FlagFill
@[expose] public section
namespace C4aCapSet.Flag
open Filter Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
noncomputable def z0 : ℝ := 222967576592 / 100000000000
noncomputable def s0 : ℝ := 100395672277 / 100000000000
noncomputable def v0 : ℝ := 10015477485627 / 10000000000000
noncomputable def p0 : ℝ := 10070162323929 / 10000000000000
noncomputable def q0 : ℝ := 10054445267106 / 10000000000000

theorem flag_prices (bs : HasBlock 253) (bv : HasBlock 647)
    (bp : HasBlock 143) (bq : HasBlock 184) : NeedFill := by
  have hz : 0 < z0 := by norm_num [z0]
  have haz : z0 < capSetConstant := lt_of_lt_of_le (by norm_num [z0]) lower_v3
  have hs : 0 < s0 := by norm_num [s0]
  have hv : 0 < v0 := by norm_num [v0]
  have hp : 0 < p0 := by norm_num [p0]
  have hq : 0 < q0 := by norm_num [q0]
  obtain ⟨L,hL,hcap⟩ := exists_Lz_lower hz haz
  have h_s : Rate (1 / 22) s0 := rate_of_block (by decide) bs hz hL hcap
    (by norm_num) hs (by norm_num [s0,z0,eta])
  have h_v : Rate (1 / (12 + 44 * s0)) v0 := rate_of_block (by decide) bv hz hL hcap
    (by positivity) hv (by rw [show 647 = 256+256+135 by decide, pow_add, pow_add]; norm_num [v0,s0,z0,eta])
  have h_p : Rate ((4 + 4 * z0) / (48 + 2 * (12 + 44 * s0) * v0)) p0 :=
    rate_of_block (by decide) bp hz hL hcap (by positivity) hp
      (by norm_num [p0,v0,s0,z0,eta])
  have h_q : Rate (1 / 16) q0 := rate_of_block (by decide) bq hz hL hcap
    (by norm_num) hq (by norm_num [q0,z0,eta])
  obtain ⟨c,hc,hfill⟩ := flag_fill hz haz hs hv hp hq h_s h_v h_p h_q
  refine ⟨c,hc,fun A B => ?_⟩
  obtain ⟨C,hC,hle⟩ := hfill A B
  refine ⟨C,hC,le_trans ?_ hle⟩
  have hX : 0 ≤ X := by norm_num [X]
  have hY : 0 ≤ Y := by norm_num [Y]
  have hxl : X ≤ (48 + 2 * (12 + 44 * s0) * v0) * p0 := by norm_num [X,s0,v0,p0]
  have hyl : Y ≤ 128 * q0 := by norm_num [Y,q0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hxl A) hc.le)
    (pow_le_pow_left₀ hY hyl B) (by positivity) (by positivity)

def SmallClaim (b : ℕ) : Prop :=
  ∃ S : Finset (Fin b → ZMod 3), SameSumSafe S ∧ (∀ w ∈ S, (zeroSet w).card = 1) ∧
    10661655 * b * 2^(b-1) ≤ 33554432 * S.card

theorem block_of_small {b : ℕ} (hb : SmallClaim b) : HasBlock b := by
  classical
  obtain ⟨S,hS,hw,hn⟩ := hb
  intro x hx
  refine ⟨S,hS,?_⟩
  have wt : ∀ w ∈ S, wtWord (fun _ => x) w = x * (1/2 : ℝ)^(b-1) := by
    intro w h
    unfold wtWord wtSym
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => w i = 0)]
    have he : (Finset.univ.filter (fun i => w i = 0)).card = 1 := hw w h
    have hnz : (Finset.univ.filter (fun i => ¬w i = 0)).card = b-1 := by
      have hh := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = 0)
      rw [he, Finset.card_univ, Fintype.card_fin] at hh
      omega
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => w i = 0), (if w i = 0 then x else (1/2:ℝ)) =
        ∏ _i ∈ Finset.univ.filter (fun i => w i = 0), x :=
      Finset.prod_congr rfl fun i hi => ite_eq_left (Finset.mem_filter.mp hi).2
    have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬w i = 0), (if w i = 0 then x else (1/2:ℝ)) =
        ∏ _i ∈ Finset.univ.filter (fun i => ¬w i = 0), (1/2:ℝ) :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_filter.mp hi).2
    rw [h1,h2,Finset.prod_const,Finset.prod_const,he,hnz,pow_one]
  unfold wtSet
  rw [Finset.sum_congr rfl wt, Finset.sum_const, nsmul_eq_mul]
  have hr : (10661655:ℝ) * b * 2^(b-1) ≤ 33554432 * (S.card:ℝ) := by exact_mod_cast hn
  unfold eta
  rw [div_pow,one_pow]
  field_simp
  nlinarith only [hr,mul_le_mul_of_nonneg_right hr hx.le]

theorem from_four_finite_claims (a : SmallClaim 253) (b : SmallClaim 647)
    (c : SmallClaim 143) (d : SmallClaim 184) :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (22296926 / 10000000 : ℝ) < capSetConstant :=
  conditional_growth (flag_prices (block_of_small a) (block_of_small b)
    (block_of_small c) (block_of_small d))

#print axioms flag_prices
#print axioms from_four_finite_claims
end C4aCapSet.Flag
