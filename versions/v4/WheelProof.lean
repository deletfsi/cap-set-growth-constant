module
public import KeyArcs
@[expose] public section
namespace C4aCapSet.Flag
open Table
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {b : ℕ}

lemma two_of_three {d e f g : ℕ} (hd : d < 5) (he : e < 5) (hf : f < 5) (hg : g < 5)
    (a : subD d e) (c : subD d f) (h : subD d g)
    (de : d ≠ e) (df : d ≠ f) (dg : d ≠ g) (eq : e=f ∨ f=g ∨ g=e) :
    ∃ t, lit d t = false ∧ lit e t = true ∧ lit f t = true ∧ lit g t = true := by
  have p {x y : ℕ} (hx : x<5) (hy : y<5) (dx : subD d x) (dy : subD d y)
      (nx : d ≠ x) (ny : d ≠ y) : ∃ t, lit d t = false ∧ lit x t = true ∧ lit y t = true :=
    common_probe ⟨_,hd⟩ ⟨_,hx⟩ ⟨_,hy⟩ dx dy (fun z => nx (congrArg Fin.val z)) (fun z => ny (congrArg Fin.val z))
  rcases eq with rfl|rfl|rfl
  · obtain ⟨t,l,m,n⟩ := p he hg a h de dg
    exact ⟨t,l,m,m,n⟩
  · obtain ⟨t,l,m,n⟩ := p he hf a c de df
    exact ⟨t,l,m,n,n⟩
  · obtain ⟨t,l,m,n⟩ := p hg hf h c dg df
    exact ⟨t,l,m,n,m⟩

lemma same_profile {B : Blocks b} {X Y Z U V R W : Sub b} {u v w : ℕ}
    (hw : rk W ≤ 5) (hu : U ≤ W) (hv : V ≤ W) (hr : R ≤ W)
    (mx : U ⊓ V = X) (my : V ⊓ R = Y) (mz : R ⊓ U = Z)
    (px : pair 3 X U) (py : pair 3 Y V) (pz : pair 3 Z R)
    (ju : Jump B X U u) (jv : Jump B Y V v) (jw : Jump B Z R w)
    (tu : hit (profile B X) u = true) (tv : hit (profile B Y) v = true)
    (tw : hit (profile B Z) w = true) (xy : profile B X = profile B Y)
    (xz : profile B X = profile B Z) : False := by
  rw [← xy] at tv
  rw [← xz] at tw
  have he := (row_aux (profile_lt B X) ju.small tu).2
  have bv := he v jv.small tv
  have bw := he w jw.small tw
  have rep : u=v ∨ v=w ∨ w=u := by
    by_contra! h
    exact no_difference (profile_lt B X) ju.small jv.small jw.small (fun _ _ => h) tu tv tw
  let i := block u
  have hi : i<5 := ju.inside
  have eq : D B U i = D B V i ∨ D B V i = D B R i ∨ D B R i = D B U i := by
    rcases rep with rfl|rfl|rfl
    · exact Or.inl (d_eq (ju.up.trans (by rw [xy,← jv.up])) i hi)
    · exact Or.inr (Or.inl (d_eq (jv.up.trans (by rw [← xy,xz,← jw.up])) i hi))
    · exact Or.inr (Or.inr (d_eq (jw.up.trans (by rw [← xz,← ju.up])) i hi))
  have xv : X ≤ V := mx ▸ inf_le_right
  have yr : Y ≤ R := my ▸ inf_le_right
  have zu : Z ≤ U := mz ▸ inf_le_right
  obtain ⟨xu,rx,ru⟩ := px
  obtain ⟨yv,ry,rv⟩ := py
  obtain ⟨zr,rz,rr⟩ := pz
  have j1 : D B X i ≠ D B U i := ju.localStep.2.1
  have j2 : D B Y i ≠ D B V i := by unfold i; rw [bv]; exact jv.localStep.2.1
  have j3 : D B Z i ≠ D B R i := by unfold i; rw [bw]; exact jw.localStep.2.1
  have tz := cover_equal xu zu (by omega) (by omega) hi j1 xz
  have ty := (cover_equal yv xv (by omega) (by omega) hi j2 xy.symm).symm
  have m2 := subD_mono B yv i
  have m3 := subD_mono B zr i
  rw [← d_eq xy i hi] at j2 m2
  rw [← d_eq xz i hi] at j3 m3
  obtain ⟨t,tf,t1,t2,t3⟩ := two_of_three (digit_small _ _) (digit_small _ _) (digit_small _ _) (digit_small _ _)
      (subD_mono B xu i) m2 m3 j1 j2 j3 eq
  simp only [light] at tf t1 t2 t3
  have gw := tail_gap B (xu.trans hu) i
  have gu := tail_gap B xu i
  have gv := tail_gap B xv i
  have lt1 := (order_grade B xu i).2 j1
  have lt2 := (order_grade B xv i).2 j2
  have e1 := shift_grade B X i
  have e2 := shift_grade B U i
  have e3 := shift_grade B V i
  have uu := rk_le (tail_mono B xu (i+1))
  have vv := rk_le (tail_mono B xv (i+1))
  exact probe_two (by omega) (tail_mono B hu i) (tail_mono B hv i) (tail_mono B hr i)
    (by omega) (by omega) (by rw [← tail_meet,mx]) (by rw [← tail_meet,my,ty])
    (by rw [← tail_meet,mz,tz]) tf t1 t2 t3

lemma safe_flag (B : Blocks b) : WheelFree 3 (flagMatch B) := by
  intro W U V R hw hu hv hr px py pz ex ey ez
  obtain ⟨u,ju,tu⟩ := matched_jump px.1 (by rw [px.2.1,px.2.2]) ex
  obtain ⟨v,jv,tv⟩ := matched_jump py.1 (by rw [py.2.1,py.2.2]) ey
  obtain ⟨w,jw,tw⟩ := matched_jump pz.1 (by rw [pz.2.1,pz.2.2]) ez
  have finish := same_profile hw hu hv hr rfl rfl rfl px py pz ju jv jw tu tv tw
  let X := U ⊓ V
  let Y := V ⊓ R
  let Z := R ⊓ U
  let K := U ⊓ V ⊓ R
  have dup (A C : Sub b) : A ⊓ (A ⊓ C) = A ⊓ C := by rw [← inf_assoc,inf_idem]
  have mx : X ⊓ Z = K := by simp only [X,Z,K,inf_left_comm,inf_comm,dup]
  have my : Y ⊓ X = K := by simp only [X,Y,K,inf_left_comm,inf_comm,dup]
  have mz : Z ⊓ Y = K := by simp only [Y,Z,K,inf_left_comm,inf_comm,inf_idem]
  have kx : K ≤ X := inf_le_left
  have ky : K ≤ Y := my ▸ inf_le_left
  have kz : K ≤ Z := mz ▸ inf_le_left
  have rx : rk X = 3 := px.2.1
  have ry : rk Y = 3 := py.2.1
  have rz : rk Z = 3 := pz.2.1
  by_cases high : 3 ≤ rk K
  · have a := rk_eq_sub kx (by omega)
    have c := rk_eq_sub ky (by omega)
    have d := rk_eq_sub kz (by omega)
    exact finish (congrArg _ (a.symm.trans c)) (congrArg _ (a.symm.trans d))
  have xu : X ≤ U := inf_le_left
  have yv : Y ≤ V := inf_le_left
  have zr : Z ≤ R := inf_le_left
  have xv : X ≤ V := inf_le_right
  have yr : Y ≤ R := inf_le_right
  have zu : Z ≤ U := inf_le_right
  have ru : rk U = rk X + 1 := by rw [rx,px.2.2]
  have rv : rk V = rk Y + 1 := by rw [ry,py.2.2]
  have rr : rk R = rk Z + 1 := by rw [rz,pz.2.2]
  have low := meet_bound xu zu ru
  rw [mx] at low
  have r1 : rk X = rk K+1 := by omega
  have r2 : rk Y = rk K+1 := by omega
  have r3 : rk Z = rk K+1 := by omega
  obtain ⟨z,jz⟩ := reveal xu zu ru.le r3 mx ju
  obtain ⟨x,jx⟩ := reveal yv xv rv.le r1 my jv
  obtain ⟨y,jy⟩ := reveal zr yr rr.le r2 mz jw
  have l1 := make_link xu zu ru.le r3 mx ju jx jz tu
  have l2 := make_link yv xv rv.le r1 my jv jy jx tv
  have l3 := make_link zr yr rr.le r2 mz jw jz jy tw
  have h := rank_total B K
  obtain ⟨a,c⟩ := link_triangle (profile_lt B K) (by omega) jx.key jz.key jy.key
    (by rw [← jx.up]; exact profile_lt ..) (by rw [← jz.up]; exact profile_lt ..) l1 l3 l2
  subst y
  subst z
  exact finish (jx.up.trans jy.up.symm) (jx.up.trans jz.up.symm)
#print axioms safe_flag

end
end C4aCapSet.Flag
