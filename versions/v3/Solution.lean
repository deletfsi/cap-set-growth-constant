module

public import Growth
public import CapSetLowerBound.BootstrapCertsAndMain

/-!
# Growth bound from fourteen affine planes at the pivot boundary
The four certificates are verified by kernel reduction.
The inherited checker and step theorem are credited in the repository README.
-/

@[expose] public section
namespace C4aCapSet
open Filter Topology

def stage1 : StepCert :=
  { zn := 2, zd := 1
    sn := 5017493078459, sd := 5000000000000
    vn := 5006845281433, vd := 5000000000000
    pn := 10056902832451, pd := 10000000000000
    qn := 2512033688517, qd := 2500000000000
    v00 := 1000000000000, v01 := 894371491571
    vm0 := 1000000000000, vm1 := 616939415873
    vp0 := 1000000000000, vp1 := 949741871905
    tn := 222933754980, td := 100000000000 }

theorem stage1_loss1 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage1.sn stage1.sd) (ratUp stage1.vn stage1.vd)) (ratUp stage1.pn stage1.pd))
      (128 * ratUp stage1.qn stage1.qd)
      sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0)) =
      ⟨68087114416300825, 117015156850025060, 101559815664191009, 165497003383441985⟩ := by decide +kernel

theorem stage1_loss2 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage1.sn stage1.sd) (ratUp stage1.vn stage1.vd)) (ratUp stage1.pn stage1.pd))
      (128 * ratUp stage1.qn stage1.qd)
      sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s)) =
      ⟨110490033415512725, 139208387360846360, 99848550331402231, 131290851150064010⟩ := by decide +kernel

theorem stage1_ok : checkBootstrapStep stage1 = true := by
  unfold checkBootstrapStep
  dsimp only
  rw [stage1_loss1, stage1_loss2]
  decide +kernel

def stage2 : StepCert :=
  { zn := 222933754979, zd := 100000000000
    sn := 2509831804759, sd := 2500000000000
    vn := 10015383996761, vd := 10000000000000
    pn := 10069730118253, pd := 10000000000000
    qn := 31419108657, qd := 31250000000
    v00 := 1000000000000, v01 := 895589783076
    vm0 := 1000000000000, vm1 := 617705428041
    vp0 := 1000000000000, vp1 := 951018134227
    tn := 222967867497, td := 100000000000 }

theorem stage2_loss1 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage2.sn stage2.sd) (ratUp stage2.vn stage2.vd)) (ratUp stage2.pn stage2.pd))
      (128 * ratUp stage2.qn stage2.qd)
      sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0)) =
      ⟨79029135386442906, 135793429937385722, 118012698811058185, 192258211021807400⟩ := by decide +kernel

theorem stage2_loss2 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage2.sn stage2.sd) (ratUp stage2.vn stage2.vd)) (ratUp stage2.pn stage2.pd))
      (128 * ratUp stage2.qn stage2.qd)
      sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s)) =
      ⟨128277369710002340, 161549231499552762, 116057318166345326, 152549626984717699⟩ := by decide +kernel

theorem stage2_ok : checkBootstrapStep stage2 = true := by
  unfold checkBootstrapStep
  dsimp only
  rw [stage2_loss1, stage2_loss2]
  decide +kernel

def stage3 : StepCert :=
  { zn := 27870983437, zd := 12500000000
    sn := 2007866667763, sd := 2000000000000
    vn := 10015386383751, vd := 10000000000000
    pn := 1258718544017, pd := 1250000000000
    qn := 2513530801043, qd := 2500000000000
    v00 := 1000000000000, v01 := 895591515226
    vm0 := 1000000000000, vm1 := 617706517310
    vp0 := 1000000000000, vp1 := 951019948744
    tn := 222967915841, td := 100000000000 }

theorem stage3_loss1 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage3.sn stage3.sd) (ratUp stage3.vn stage3.vd)) (ratUp stage3.pn stage3.pd))
      (128 * ratUp stage3.qn stage3.qd)
      sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0)) =
      ⟨79045826119055457, 135822071051980909, 118037809665509299, 192299049330643007⟩ := by decide +kernel

theorem stage3_loss2 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage3.sn stage3.sd) (ratUp stage3.vn stage3.vd)) (ratUp stage3.pn stage3.pd))
      (128 * ratUp stage3.qn stage3.qd)
      sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s)) =
      ⟨128304505333583275, 161583306220973849, 116082060119961485, 152582071537368668⟩ := by decide +kernel

theorem stage3_ok : checkBootstrapStep stage3 = true := by
  unfold checkBootstrapStep
  dsimp only
  rw [stage3_loss1, stage3_loss2]
  decide +kernel

def stage4 : StepCert :=
  { zn := 696774737, zd := 312500000
    sn := 10039333347487, sd := 10000000000000
    vn := 5007693193567, vd := 5000000000000
    pn := 1258718547247, pd := 1250000000000
    qn := 2513530804031, qd := 2500000000000
    v00 := 1000000000000, v01 := 895591517681
    vm0 := 1000000000000, vm1 := 617706518854
    vp0 := 1000000000000, vp1 := 951019951315
    tn := 222967915909, td := 100000000000 }

theorem stage4_loss1 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage4.sn stage4.sd) (ratUp stage4.vn stage4.vd)) (ratUp stage4.pn stage4.pd))
      (128 * ratUp stage4.qn stage4.qd)
      sc0_S1 scA_S1 scB_S1 (fun s => decide (s < 0)) =
      ⟨79045849774584740, 135822111644604632, 118037845254781192, 192299107210210851⟩ := by decide +kernel

theorem stage4_loss2 :
    computeKBad1DUp
      (fmulUp (48 * fpScale + 2 * fmulUp (12 * fpScale + 44 * ratUp stage4.sn stage4.sd) (ratUp stage4.vn stage4.vd)) (ratUp stage4.pn stage4.pd))
      (128 * ratUp stage4.qn stage4.qd)
      sc0_S2 scA_S2 scB_S2 (fun s => decide (0 < s)) =
      ⟨128304543792508940, 161583354514567027, 116082095186402680, 152582117520588717⟩ := by decide +kernel

theorem stage4_ok : checkBootstrapStep stage4 = true := by
  unfold checkBootstrapStep
  dsimp only
  rw [stage4_loss1, stage4_loss2]
  decide +kernel

/-- A certified rational lower bound. -/
theorem lower_v3 : (222967915909 / 100000000000 : ℝ) ≤ capSetConstant := by
  have h1 : (222933754980 / 100000000000 : ℝ) ≤ capSetConstant := by
    simpa [stage1] using bootstrapStep_sound stage1 stage1_ok (by simpa [stage1] using two_lt_capSetConstant)
  have h2 : (222967867497 / 100000000000 : ℝ) ≤ capSetConstant := by
    simpa [stage2] using bootstrapStep_sound stage2 stage2_ok (by dsimp [stage2]; norm_num; linarith only [h1])
  have h3 : (222967915841 / 100000000000 : ℝ) ≤ capSetConstant := by
    simpa [stage3] using bootstrapStep_sound stage3 stage3_ok (by dsimp [stage3]; norm_num; linarith only [h2])
  have h4 : (222967915909 / 100000000000 : ℝ) ≤ capSetConstant := by
    simpa [stage4] using bootstrapStep_sound stage4 stage4_ok (by dsimp [stage4]; norm_num; linarith only [h3])
  exact h4

/-- Compare with the certified bound of v2,
and identify the supremum with the limit specified in the cap set problem. -/
theorem growth_v3 :
    Tendsto rootRate atTop (𝓝 capSetConstant) ∧
    (222967738323 / 100000000000 : ℝ) < 222967915909 / 100000000000 ∧
    (222967915909 / 100000000000 : ℝ) ≤ capSetConstant :=
  ⟨rootRate_tendsto, by norm_num, lower_v3⟩

theorem strict_v3 : (222967915908 / 100000000000 : ℝ) < capSetConstant :=
  lt_of_lt_of_le (by norm_num) lower_v3

/-- Strict comparison with the earlier decimal target by an independent construction. -/
theorem above_222967897 : (222967897 / 100000000 : ℝ) < capSetConstant :=
  lt_of_lt_of_le (by norm_num) lower_v3

end C4aCapSet
