module

public import CapSetLowerBound.AlphabetCoreAndMasks
public import Mathlib.Data.Finset.Sort

/-!
# Window Markov DP and Synchronizing Pivot Matching

Defines the finite `(2, 6)` and `(4, 10)` matching tables (`table26`, `table410`),
the exact scaled Markov DP (`windowDPInt`, `windowRateQ`), window-lifting invariants,
and proves no-collision, upper-uniqueness, and no-6-cycle properties for `matchPivot`.
-/

@[expose] public section

namespace C4aCapSet

section

def table26 : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (3, 2), (4, 3), (5, 3), (6, 4), (8, 0), (9, 4), (10, 0), (12, 1), (16, 0), (17, 1), (18, 3), (20, 0), (24, 2), (32, 0), (33, 1), (34, 2), (36, 3), (40, 0), (48, 0)]

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def table410 : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (3, 2), (4, 3), (5, 4), (6, 3), (7, 3),
   (8, 0), (9, 1), (10, 4), (11, 4), (12, 0), (13, 5), (14, 4), (15, 4),
   (16, 0), (17, 3), (18, 0), (19, 5), (20, 1), (21, 1), (22, 6), (23, 5),
   (24, 2), (25, 2), (26, 5), (27, 6), (28, 5), (29, 5), (30, 5), (32, 0),
   (33, 1), (34, 2), (35, 2), (36, 3), (37, 4), (38, 3), (39, 6), (40, 0),
   (41, 1), (42, 6), (43, 2), (44, 6), (45, 7), (46, 6), (48, 0), (49, 3),
   (50, 2), (51, 3), (52, 7), (53, 6), (54, 7), (56, 6), (57, 6), (58, 6),
   (60, 6), (64, 0), (65, 1), (66, 2), (67, 2), (68, 3), (69, 3), (70, 5),
   (71, 3), (72, 0), (73, 4), (74, 0), (75, 5), (76, 1), (77, 4), (78, 7),
   (80, 0), (81, 1), (82, 3), (83, 2), (84, 3), (85, 7), (86, 3), (88, 7),
   (89, 7), (90, 7), (92, 7), (96, 0), (97, 1), (98, 4), (99, 4), (100, 0),
   (101, 3), (102, 4), (104, 7), (105, 8), (106, 7), (108, 8), (112, 2), (113, 7),
   (114, 8), (116, 8), (120, 7), (128, 0), (129, 1), (130, 2), (131, 2), (132, 3),
   (133, 3), (134, 4), (135, 3), (136, 0), (137, 4), (138, 0), (139, 4), (140, 1),
   (141, 6), (142, 4), (144, 0), (145, 1), (146, 3), (147, 5), (148, 0), (149, 1),
   (150, 6), (152, 2), (153, 2), (154, 8), (156, 8), (160, 0), (161, 1), (162, 2),
   (163, 2), (164, 3), (165, 4), (166, 8), (168, 0), (169, 4), (170, 0), (172, 1),
   (176, 0), (177, 8), (178, 3), (180, 3), (184, 8), (192, 0), (193, 1), (194, 3),
   (195, 2), (196, 0), (197, 5), (198, 8), (200, 2), (201, 1), (202, 8), (204, 5),
   (208, 0), (209, 8), (210, 0), (212, 5), (216, 9), (224, 0), (225, 3), (226, 0),
   (228, 1), (232, 9), (240, 1), (256, 0), (257, 1), (258, 2), (259, 2), (260, 3),
   (261, 3), (262, 4), (263, 3), (264, 0), (265, 4), (266, 0), (267, 5), (268, 1),
   (269, 4), (270, 4), (272, 0), (273, 1), (274, 3), (275, 2), (276, 0), (277, 5),
   (278, 6), (280, 2), (281, 1), (282, 5), (284, 5), (288, 0), (289, 1), (290, 2),
   (291, 4), (292, 3), (293, 1), (294, 3), (296, 0), (297, 2), (298, 7), (300, 7),
   (304, 0), (305, 3), (306, 2), (308, 7), (312, 9), (320, 0), (321, 1), (322, 2),
   (323, 2), (324, 3), (325, 3), (326, 5), (328, 0), (329, 4), (330, 0), (332, 1),
   (336, 0), (337, 1), (338, 3), (340, 0), (344, 2), (352, 0), (353, 1), (354, 3),
   (356, 7), (360, 4), (368, 0), (384, 0), (385, 1), (386, 2), (387, 2), (388, 3),
   (389, 4), (390, 3), (392, 0), (393, 1), (394, 9), (396, 0), (400, 0), (401, 3),
   (402, 0), (404, 1), (408, 6), (416, 0), (417, 1), (418, 4), (420, 0), (424, 6),
   (432, 6), (448, 0), (449, 1), (450, 4), (452, 0), (456, 2), (464, 2), (480, 0),
   (512, 0), (513, 1), (514, 2), (515, 2), (516, 3), (517, 3), (518, 4), (519, 3),
   (520, 0), (521, 4), (522, 0), (523, 4), (524, 1), (525, 5), (526, 4), (528, 0),
   (529, 1), (530, 3), (531, 5), (532, 0), (533, 1), (534, 6), (536, 2), (537, 2),
   (538, 5), (540, 5), (544, 0), (545, 1), (546, 2), (547, 2), (548, 3), (549, 4),
   (550, 3), (552, 0), (553, 1), (554, 6), (556, 6), (560, 0), (561, 3), (562, 2),
   (564, 7), (568, 6), (576, 0), (577, 1), (578, 2), (579, 2), (580, 3), (581, 3),
   (582, 5), (584, 0), (585, 4), (586, 0), (588, 1), (592, 0), (593, 1), (594, 3),
   (596, 3), (600, 8), (608, 0), (609, 1), (610, 4), (612, 0), (616, 8), (624, 2),
   (640, 0), (641, 1), (642, 2), (643, 2), (644, 3), (645, 3), (646, 4), (648, 0),
   (649, 4), (650, 0), (652, 1), (656, 0), (657, 1), (658, 3), (660, 0), (664, 2),
   (672, 0), (673, 1), (674, 2), (676, 3), (680, 0), (688, 0), (704, 0), (705, 1),
   (706, 2), (708, 3), (712, 0), (720, 0), (736, 1), (768, 0), (769, 1), (770, 2),
   (771, 2), (772, 3), (773, 3), (774, 4), (776, 0), (777, 4), (778, 0), (780, 1),
   (784, 0), (785, 1), (786, 3), (788, 0), (792, 7), (800, 0), (801, 1), (802, 2),
   (804, 3), (808, 0), (816, 1), (832, 0), (833, 1), (834, 3), (836, 0), (840, 2),
   (848, 0), (864, 0), (896, 0), (897, 1), (898, 4), (900, 0), (904, 2), (912, 2),
   (928, 0), (960, 0)]

def lookupTable : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (k, v) :: rest, mask => if k == mask then some v else lookupTable rest mask

def popcountW : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, mask => (mask % 2) + popcountW w (mask / 2)

def maskHas (mask j : ℕ) : Bool := (mask / 2 ^ j) % 2 == 1
def maskSet (mask j : ℕ) : ℕ := mask + 2 ^ j
def maskClear (mask j : ℕ) : ℕ := mask - 2 ^ j

def checkTableValid (m w : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  (tbl.map Prod.fst).Nodup &&
  tbl.all fun (H, t) =>
    decide (H < 2 ^ w) && decide (popcountW w H ≤ m) && decide (t < w) && !maskHas H t

def checkUpperUnique (tbl : List (ℕ × ℕ)) : Bool :=
  (tbl.map fun (H, t) => maskSet H t).Nodup

def facetNeighbors (w : ℕ) (tbl : List (ℕ × ℕ)) (H t : ℕ) : List ℕ :=
  let U := maskSet H t
  ((List.range w).filter fun j =>
    maskHas U j && (maskClear U j != H) && (lookupTable tbl (maskClear U j)).isSome).map
    (fun j => maskClear U j)

def checkNoTri (w : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  tbl.all fun (H, tH) =>
    (facetNeighbors w tbl H tH).all fun K =>
      match lookupTable tbl K with
      | none => true
      | some tK =>
        (facetNeighbors w tbl K tK).all fun L =>
          match lookupTable tbl L with
          | none => true
          | some tL => !(facetNeighbors w tbl L tL).contains H

lemma table26_valid : checkTableValid 2 6 table26 = true := by decide +kernel
lemma table26_upper_unique : checkUpperUnique table26 = true := by decide +kernel
lemma table26_no_tri : checkNoTri 6 table26 = true := by decide +kernel
lemma table410_valid : checkTableValid 4 10 table410 = true := by decide +kernel
lemma table410_upper_unique : checkUpperUnique table410 = true := by decide +kernel

lemma lookupTable_mem {tbl : List (ℕ × ℕ)} {H t : ℕ} (h : lookupTable tbl H = some t) : (H, t) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupTable] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [lookupTable] at h
    split_ifs at h with hk
    · simp only [beq_iff_eq] at hk; cases h; subst hk; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

lemma lookupTable_of_mem {tbl : List (ℕ × ℕ)} (hnd : (tbl.map Prod.fst).Nodup)
    {H t : ℕ} (hmem : (H, t) ∈ tbl) : lookupTable tbl H = some t := by
  induction tbl with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k, v⟩; simp only [List.map_cons, List.nodup_cons] at hnd; simp only [lookupTable]
    rcases List.mem_cons.1 hmem with heq | hmem'
    · cases heq; simp
    · have hne : k ≠ H := fun hk => hnd.1 (hk ▸ List.mem_map.2 ⟨(H, t), hmem', rfl⟩)
      rw [beq_false_of_ne hne]; exact ih hnd.2 hmem'

/-- Nibble H encodes the value at mask H plus one. Zero encodes a missing key.
The index is checked against the literal list on its whole support. -/
def index410 (H : ℕ) : Option ℕ :=
  if H < 1024 then
    let d := (9019518416950528558373478086511232658977980824891177721180510710679486453665776364427819391851609135452050846782948185986271351477697116344786005049081572567656523914191936466422429380280547430282977324824167155028513242711469161095214436949520013341594809225335299574450911434690969605328092203636413761566717004884501604501715681501467544290979126719318845249660343933354932853714752828087073833967373194076392631399510000002495028603973248902841933378105376472156692109790417246080382506536043332696903178839754590452516315016327952050496072056403739948298026841609753462420345110404530756807762713584379647620715770225048891954783113324854004696445736503009327421354963741874804906009076730811082109005938978296054975118338024577771983114629172337123116660336059582936187072416917564003420846428230672326718723161106953317667315582125624510582276480348860516849031764237268246531994594252574490627184921940442861734386538130674255188265840668523139706693178464343702219094600976436785592245150940901525319266019835005140381718306200619986064391014397245305934390890366446768979008485549582008801521768023260460627040947131424706304421561979787365593889 / 16 ^ H) % 16
    if d == 0 then none else some (d - 1)
  else none

lemma lookup410_eq : lookupTable table410 = index410 := by
  have hs : (List.range 1024).filter (fun H => (index410 H).isSome) =
      table410.map Prod.fst := by decide +kernel
  have hv : table410.all (fun p => index410 p.1 == some p.2) = true := by decide +kernel
  have hn : (table410.map Prod.fst).Nodup := by
    have h := table410_valid
    unfold checkTableValid at h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  funext H
  cases h : lookupTable table410 H with
  | some t =>
    exact (eq_of_beq (List.all_eq_true.mp hv (H,t) (lookupTable_mem h))).symm
  | none =>
    cases hh : index410 H with
    | none => rfl
    | some t =>
      have hb : H < 1024 := by
        by_contra hge
        simp only [index410, hge, ↓reduceIte] at hh
        contradiction
      have hm : H ∈ table410.map Prod.fst := by
        rw [← hs]
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, by simp only [hh, Option.isSome_some]⟩
      obtain ⟨⟨k,v⟩,hp,rfl⟩ := List.mem_map.mp hm
      have hh' := lookupTable_of_mem hn hp
      rw [hh'] at h
      contradiction

def neighborsUsing (w : ℕ) (idx : ℕ → Option ℕ) (H t : ℕ) : List ℕ :=
  let U := maskSet H t
  ((List.range w).filter fun j =>
    maskHas U j && (maskClear U j != H) && (idx (maskClear U j)).isSome).map
    (fun j => maskClear U j)

def triUsing (w : ℕ) (idx : ℕ → Option ℕ) : ℕ × ℕ → Bool :=
  fun (H, tH) =>
    (neighborsUsing w idx H tH).all fun K =>
      match idx K with
      | none => true
      | some tK =>
        (neighborsUsing w idx K tK).all fun L =>
          match idx L with
          | none => true
          | some tL => !(neighborsUsing w idx L tL).contains H

lemma table410_no_tri : checkNoTri 10 table410 = true := by
  change table410.all (triUsing 10 (lookupTable table410)) = true
  rw [lookup410_eq]
  decide +kernel

def windowDPInt (tbl : List (ℕ × ℕ)) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ → ℕ
  | 0, _, mask, _, dep =>
      match lookupTable tbl mask, dep with
      | some t, some d => if t == d then 1 else 0
      | _, _ => 0
  | rem + 1, j, mask, ell, dep =>
      let pivTerm :=
        if ell > 0 then (2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
          windowDPInt tbl m rem (j + 1) (maskSet mask j) (ell - 1) dep
        else 0
      let missTerm :=
        match dep with
        | none =>
          2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell none +
          2 ^ (m - ell) * windowDPInt tbl m rem (j + 1) mask ell (some j)
        | some t => 2 ^ (m + 1 - ell) * windowDPInt tbl m rem (j + 1) mask ell (some t)
      pivTerm + missTerm

def dpUsing (idx : ℕ → Option ℕ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ → ℕ
  | 0, _, mask, _, dep =>
      match idx mask, dep with
      | some t, some d => if t == d then 1 else 0
      | _, _ => 0
  | rem + 1, j, mask, ell, dep =>
      let pivTerm :=
        if ell > 0 then (2 ^ ell - 1) * 2 ^ (m + 1 - ell) *
          dpUsing idx m rem (j + 1) (maskSet mask j) (ell - 1) dep
        else 0
      let missTerm :=
        match dep with
        | none =>
          2 ^ (m - ell) * dpUsing idx m rem (j + 1) mask ell none +
          2 ^ (m - ell) * dpUsing idx m rem (j + 1) mask ell (some j)
        | some t => 2 ^ (m + 1 - ell) * dpUsing idx m rem (j + 1) mask ell (some t)
      pivTerm + missTerm

lemma dpUsing_eq (tbl : List (ℕ × ℕ)) (m rem j mask ell : ℕ) (dep : Option ℕ) :
    windowDPInt tbl m rem j mask ell dep = dpUsing (lookupTable tbl) m rem j mask ell dep := by
  induction rem generalizing j mask ell dep with
  | zero => rfl
  | succ r ih => dsimp only [windowDPInt, dpUsing]; simp only [ih]

lemma windowDPInt_26_val : windowDPInt table26 2 6 0 0 2 none = 93248 := by decide +kernel
lemma windowDPInt_410_val : windowDPInt table410 4 10 0 0 4 none = 364305053745152 := by
  rw [dpUsing_eq, lookup410_eq]
  decide +kernel

def windowRateQ (tbl : List (ℕ × ℕ)) (m w : ℕ) : ℚ :=
  (windowDPInt tbl m w 0 0 m none : ℚ) / (2 ^ (w * (m + 1)) : ℚ)

lemma windowRateQ_26 : windowRateQ table26 2 6 = 10199 / 28672 := by unfold windowRateQ; rw [windowDPInt_26_val]; norm_num
lemma windowRateQ_410 : windowRateQ table410 4 10 = 11117707939 / 34359738368 := by unfold windowRateQ; rw [windowDPInt_410_val]; norm_num
lemma windowDPInt_small_val : windowDPInt table410 3 10 0 0 3 none = 367422078976 := by
  rw [dpUsing_eq, lookup410_eq]
  decide +kernel
lemma windowRateQ_small : windowRateQ table410 3 10 = 350401 / 1048576 := by unfold windowRateQ; rw [windowDPInt_small_val]; norm_num
lemma windowRateQ_26_eq_e : windowRateQ table26 2 6 * (1 - (2 : ℚ)⁻¹ ^ 3) = 10199 / 32768 := by rw [windowRateQ_26]; norm_num
lemma windowRateQ_410_eq_e : windowRateQ table410 4 10 * (1 - (2 : ℚ)⁻¹ ^ 5) = 344648946109 / 1099511627776 := by rw [windowRateQ_410]; norm_num

lemma table_entry_props {m w : ℕ} {tbl : List (ℕ × ℕ)}
    (hval : checkTableValid m w tbl = true) {H t : ℕ} (h : lookupTable tbl H = some t) :
    H < 2 ^ w ∧ popcountW w H ≤ m ∧ t < w ∧ maskHas H t = false := by
  unfold checkTableValid at hval; simp only [Bool.and_eq_true, List.all_eq_true] at hval
  have h1 := hval.2 (H, t) (lookupTable_mem h); simp only [decide_eq_true_eq, Bool.not_eq_true'] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

lemma maskHas_eq_testBit (mask j : ℕ) : maskHas mask j = mask.testBit j := by
  unfold maskHas; rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : (mask / 2 ^ j) % 2 == 1
  · simp only [beq_eq_false_iff_ne] at h; simp [h]
  · simp only [beq_iff_eq] at h; simp [h]

lemma testBit_add_two_pow {mask j : ℕ} (hj : mask.testBit j = false) (k : ℕ) :
    (mask + 2 ^ j).testBit k = (mask.testBit k || decide (k = j)) := by
  have hdisj : ∀ n, mask.testBit n = true → (2 ^ j).testBit n = false := fun n hn => by
    rw [Nat.testBit_two_pow]; by_cases hjn : j = n
    · subst hjn; exact absurd (hj.symm.trans hn) (by decide)
    · exact decide_eq_false hjn
  rw [testBit_add_of_disj k mask (2 ^ j) hdisj, Nat.testBit_two_pow]
  by_cases hkj : k = j
  · subst hkj; simp
  · rw [decide_eq_false hkj, decide_eq_false (show j ≠ k from fun h => hkj h.symm), Bool.or_false]

lemma maskHas_maskSet {mask j : ℕ} (hj : maskHas mask j = false) (k : ℕ) :
    maskHas (maskSet mask j) k = (maskHas mask k || decide (k = j)) := by
  simp only [maskSet, maskHas_eq_testBit] at hj ⊢; exact testBit_add_two_pow hj k

lemma maskClear_maskSet {mask j : ℕ} : maskClear (maskSet mask j) j = mask := by unfold maskClear maskSet; omega

lemma maskSet_maskClear {U j : ℕ} (hj : maskHas U j = true) : maskSet (maskClear U j) j = U := by
  unfold maskSet maskClear
  have hge : 2 ^ j ≤ U := by
    rw [maskHas_eq_testBit] at hj; by_contra hlt; push Not at hlt
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at hj; simp at hj
  omega

lemma maskHas_maskClear_self {U j : ℕ} (hj : maskHas U j = true) : maskHas (maskClear U j) j = false := by
  have hge : 2 ^ j ≤ U := by
    rw [maskHas_eq_testBit] at hj; by_contra hlt; push Not at hlt
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at hj; simp at hj
  unfold maskClear; unfold maskHas at hj ⊢
  have hsub : (U - 2 ^ j) / 2 ^ j = U / 2 ^ j - 1 := by
    have hdiv := Nat.add_div_right (U - 2 ^ j) (Nat.two_pow_pos j); rw [Nat.sub_add_cancel hge] at hdiv; rw [hdiv]; simp
  rw [hsub]; simp only [beq_iff_eq] at hj; rw [show (U / 2 ^ j - 1) % 2 = 0 by omega]; rfl

lemma eq_of_maskHas_eq {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ j < w, maskHas a j = maskHas b j) : a = b := by
  apply Nat.eq_of_testBit_eq; intro j; by_cases hj : j < w
  · simpa only [maskHas_eq_testBit] using h j hj
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma table_upper_inj {m w : ℕ} {tbl : List (ℕ × ℕ)}
    (_hval : checkTableValid m w tbl = true) (huniq : checkUpperUnique tbl = true)
    {H1 t1 H2 t2 : ℕ} (h1 : lookupTable tbl H1 = some t1) (h2 : lookupTable tbl H2 = some t2)
    (heq : maskSet H1 t1 = maskSet H2 t2) : H1 = H2 ∧ t1 = t2 := by
  unfold checkUpperUnique at huniq
  have hnd : (tbl.map fun (H, t) => maskSet H t).Nodup := of_decide_eq_true huniq
  have hpair : (H1, t1) = (H2, t2) := by
    by_contra hne
    rcases List.mem_iff_get.1 (lookupTable_mem h1) with ⟨i1, hi1⟩
    rcases List.mem_iff_get.1 (lookupTable_mem h2) with ⟨i2, hi2⟩
    have hine : i1 ≠ i2 := fun he => hne (by rw [← hi1, ← hi2, he])
    have hm_eq : (tbl.map fun (H, t) => maskSet H t).get ⟨i1.val, by simp⟩ =
        (tbl.map fun (H, t) => maskSet H t).get ⟨i2.val, by simp⟩ := by
      simp only [List.get_eq_getElem, List.getElem_map]
      have h1' : tbl[i1.val] = (H1, t1) := hi1; have h2' : tbl[i2.val] = (H2, t2) := hi2
      rw [h1', h2']; exact heq
    exact hine (Fin.ext (by simpa using congrArg Fin.val ((List.Nodup.get_inj_iff hnd).1 hm_eq)))
  exact Prod.mk.inj hpair

lemma table_no_tri_sound {m w : ℕ} {tbl : List (ℕ × ℕ)}
    (_hval : checkTableValid m w tbl = true) (htri : checkNoTri w tbl = true)
    {H1 t1 H2 t2 H3 t3 : ℕ} (h1 : lookupTable tbl H1 = some t1)
    (h2 : lookupTable tbl H2 = some t2) (h3 : lookupTable tbl H3 = some t3)
    (hne12 : H2 ≠ H1) (hne23 : H3 ≠ H2) (hne31 : H1 ≠ H3)
    {j1 j2 j3 : ℕ} (hj1 : j1 < w) (hj2 : j2 < w) (hj3 : j3 < w)
    (hb1 : maskHas (maskSet H1 t1) j1 = true) (hf1 : H2 = maskClear (maskSet H1 t1) j1)
    (hb2 : maskHas (maskSet H2 t2) j2 = true) (hf2 : H3 = maskClear (maskSet H2 t2) j2)
    (hb3 : maskHas (maskSet H3 t3) j3 = true) (hf3 : H1 = maskClear (maskSet H3 t3) j3) : False := by
  have mem_nb : ∀ {H t K tK j : ℕ}, lookupTable tbl K = some tK → j < w →
      maskHas (maskSet H t) j = true → K = maskClear (maskSet H t) j → K ≠ H →
      K ∈ facetNeighbors w tbl H t := fun {H t K tK j} hK hj hb hf hne => by
    unfold facetNeighbors; rw [List.mem_map]; refine ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩, hf.symm⟩
    simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨hb, by rwa [← hf]⟩, by rw [← hf, hK]; rfl⟩
  have hK := mem_nb h2 hj1 hb1 hf1 hne12; have hL := mem_nb h3 hj2 hb2 hf2 hne23; have hH := mem_nb h1 hj3 hb3 hf3 hne31
  unfold checkNoTri at htri
  have c2 := List.all_eq_true.1 (List.all_eq_true.1 htri (H1, t1) (lookupTable_mem h1)) H2 hK
  rw [h2] at c2; dsimp only at c2
  have c3 := List.all_eq_true.1 c2 H3 hL
  rw [h3] at c3; dsimp only at c3
  rw [List.contains_iff_mem.2 hH] at c3; exact Bool.false_ne_true c3

def nthElem {b : ℕ} (P : Finset (Fin b)) (k : ℕ) : ℕ :=
  match (P.sort (· ≤ ·))[k]? with | some x => x.val | none => 0

def winStart {b : ℕ} (m : ℕ) (P : Finset (Fin b)) : ℕ :=
  if P.card ≤ m then 0 else nthElem P (P.card - m - 1) + 1

def winMask {b : ℕ} (u w : ℕ) (P : Finset (Fin b)) : ℕ :=
  (List.range w).foldl (fun acc j =>
    if h : u + j < b then if (⟨u + j, h⟩ : Fin b) ∈ P then acc + 2 ^ j else acc else acc) 0

def matchPivot (b : ℕ) (P : Finset (Fin b)) : Option (Fin b) :=
  let s := P.card
  if s = 0 then none
  else if s = 1 then let p := nthElem P 0; if h : p + 1 < b then some ⟨p + 1, h⟩ else none
  else if s = 2 then match lookupTable table26 (winMask 0 6 P) with
    | some t => if h : t < b then some ⟨t, h⟩ else none | none => none
  else let u := winStart 4 P; match lookupTable table410 (winMask u 10 P) with
    | some t => if h : u + t < b then some ⟨u + t, h⟩ else none | none => none

lemma sort_length {b : ℕ} (P : Finset (Fin b)) : (P.sort (· ≤ ·)).length = P.card := Finset.length_sort _

lemma sort_strictMono {b : ℕ} (P : Finset (Fin b)) :
    ∀ i j (hi : i < (P.sort (· ≤ ·)).length) (hj : j < (P.sort (· ≤ ·)).length),
      i < j → ((P.sort (· ≤ ·))[i]'hi).val < ((P.sort (· ≤ ·))[j]'hj).val := by
  have hpw := Finset.pairwise_sort P (· ≤ ·); have hnd := Finset.sort_nodup P (· ≤ ·)
  intro i j hi hj hij
  have hle : (P.sort (· ≤ ·))[i]'hi ≤ (P.sort (· ≤ ·))[j]'hj := (List.pairwise_iff_getElem.1 hpw) i j hi hj hij
  have hne : (P.sort (· ≤ ·))[i]'hi ≠ (P.sort (· ≤ ·))[j]'hj := fun heq => by
    apply List.nodup_iff_getElem?_ne_getElem?.1 hnd i j hij hj
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, heq]
  exact lt_of_le_of_ne hle (fun hv => hne (Fin.ext hv))

lemma mem_sort_iff {b : ℕ} (P : Finset (Fin b)) (x : Fin b) : x ∈ P.sort (· ≤ ·) ↔ x ∈ P := Finset.mem_sort _
lemma sort_getElem_mem {b : ℕ} (P : Finset (Fin b)) {k : ℕ} (hk : k < (P.sort (· ≤ ·)).length) :
    (P.sort (· ≤ ·))[k]'hk ∈ P := (mem_sort_iff P _).1 (List.getElem_mem hk)

lemma card_filter_lt_eq_index {b : ℕ} (P : Finset (Fin b)) {k : ℕ} (hk : k < (P.sort (· ≤ ·)).length) :
    (P.filter fun y : Fin b => y.val < ((P.sort (· ≤ ·))[k]'hk).val).card = k := by
  have hsm := sort_strictMono P; let L := P.sort (· ≤ ·)
  have hset : P.filter (fun y : Fin b => y.val < (L[k]'hk).val) =
      (Finset.range k).image (fun i => if hi : i < L.length then L[i]'hi else L[k]'hk) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hyP, hylt⟩
      rcases List.mem_iff_getElem.1 ((mem_sort_iff P y).2 hyP) with ⟨i, hi, rfl⟩
      have hik : i < k := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hki
        · exact Nat.lt_irrefl _ hylt
        · exact Nat.lt_asymm hylt (hsm k i hk hi hki)
      exact ⟨i, hik, dite_eq_left hi⟩
    · rintro ⟨i, hik, rfl⟩
      have hi : i < L.length := lt_trans hik hk
      simp only [hi, ↓reduceDIte]; exact ⟨sort_getElem_mem P hi, hsm i k hi hk hik⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  have hi' := lt_trans hi hk; have hj' := lt_trans hj hk
  dsimp only [L] at hij; simp only [hi', hj', ↓reduceDIte] at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.ne_of_lt (hsm i j hi' hj' hlt) (congrArg Fin.val hij)
  · exact Nat.ne_of_gt (hsm j i hj' hi' hgt) (congrArg Fin.val hij)

lemma nthElem_mono_subset {b : ℕ} {P Q : Finset (Fin b)} (hsub : P ⊆ Q) {k : ℕ} (hk : k < P.card) :
    nthElem Q k ≤ nthElem P k := by
  have hkP : k < (P.sort (· ≤ ·)).length := by rw [sort_length]; exact hk
  have hkQ : k < (Q.sort (· ≤ ·)).length := by rw [sort_length]; exact lt_of_lt_of_le hk (Finset.card_le_card hsub)
  unfold nthElem; simp only [List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkQ]
  by_contra hgt; push Not at hgt
  let xP := (P.sort (· ≤ ·))[k]'hkP; let xQ := (Q.sort (· ≤ ·))[k]'hkQ
  have hsub_lt : insert xP (P.filter fun y => y.val < xP.val) ⊆ Q.filter fun y => y.val < xQ.val := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_filter] at hy ⊢
    rcases hy with rfl | ⟨hyP, hylt⟩
    · exact ⟨hsub (sort_getElem_mem P hkP), hgt⟩
    · exact ⟨hsub hyP, lt_trans hylt hgt⟩
  have hc1 : (insert xP (P.filter fun y => y.val < xP.val)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simp)]; congr 1; exact card_filter_lt_eq_index P hkP
  have hc2 : (Q.filter fun y => y.val < xQ.val).card = k := card_filter_lt_eq_index Q hkQ
  have := Finset.card_le_card hsub_lt; omega

lemma nthElem_insert_gt {b : ℕ} {P : Finset (Fin b)} {d : Fin b} {r : ℕ}
    (hr : r ≤ P.card) (hd : ∀ k < r, nthElem P k < d.val) :
    ∀ k < r, nthElem (insert d P) k = nthElem P k := fun k hkr => by
  have hsub : P ⊆ insert d P := Finset.subset_insert d P
  have hkP : k < P.card := lt_of_lt_of_le hkr hr
  have hk1 : k < (P.sort (· ≤ ·)).length := by rw [sort_length]; exact hkP
  have hk2 : k < ((insert d P).sort (· ≤ ·)).length := by rw [sort_length]; exact lt_of_lt_of_le hkP (Finset.card_le_card hsub)
  refine le_antisymm (nthElem_mono_subset hsub hkP) ?_
  unfold nthElem; simp only [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
  by_contra hlt; push Not at hlt
  let x1 := (P.sort (· ≤ ·))[k]'hk1; let x2 := ((insert d P).sort (· ≤ ·))[k]'hk2
  have hxd : x2.val < d.val := lt_trans hlt (by
    have := hd k hkr; unfold nthElem at this; simp only [List.getElem?_eq_getElem hk1] at this; exact this)
  have hsub2 : insert x2 ((insert d P).filter fun y => y.val < x2.val) ⊆ P.filter fun y => y.val < x1.val := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_filter] at hy ⊢
    rcases hy with rfl | ⟨hyI, hylt⟩
    · exact ⟨(Finset.mem_insert.1 (sort_getElem_mem (insert d P) hk2)).resolve_left (fun h => Nat.ne_of_lt hxd (congrArg Fin.val h)), hlt⟩
    · exact ⟨hyI.resolve_left (fun h => Nat.ne_of_lt (lt_trans hylt hxd) (congrArg Fin.val h)), lt_trans hylt hlt⟩
  have hc1 : (insert x2 ((insert d P).filter fun y => y.val < x2.val)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem (by simp)]; congr 1; exact card_filter_lt_eq_index (insert d P) hk2
  have hc2 : (P.filter fun y => y.val < x1.val).card = k := card_filter_lt_eq_index P hk1
  have := Finset.card_le_card hsub2; omega

lemma winMask_lt {b : ℕ} (u w : ℕ) (P : Finset (Fin b)) : winMask u w P < 2 ^ w := by
  unfold winMask
  suffices ∀ n, (List.range n).foldl (fun acc j =>
      if h : u + j < b then if (⟨u + j, h⟩ : Fin b) ∈ P then acc + 2 ^ j else acc else acc) 0 < 2 ^ n from this w
  intro n; induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; split_ifs <;> rw [Nat.pow_succ] <;> omega

lemma maskHas_winMask {b : ℕ} (u w : ℕ) (P : Finset (Fin b)) {j : ℕ} (hj : j < w) :
    maskHas (winMask u w P) j = true ↔ ∃ h : u + j < b, (⟨u + j, h⟩ : Fin b) ∈ P := by
  unfold winMask
  suffices ∀ n, j < n → (maskHas ((List.range n).foldl (fun acc i =>
        if h : u + i < b then if (⟨u + i, h⟩ : Fin b) ∈ P then acc + 2 ^ i else acc else acc) 0) j = true ↔
        ∃ h : u + j < b, (⟨u + j, h⟩ : Fin b) ∈ P) from this w hj
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hjn; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range n).foldl (fun acc i =>
      if h : u + i < b then if (⟨u + i, h⟩ : Fin b) ∈ P then acc + 2 ^ i else acc else acc) 0
    have hacc_n : maskHas acc n = false := by rw [maskHas_eq_testBit]; exact Nat.testBit_lt_two_pow (winMask_lt u n P)
    by_cases hjn' : j = n
    · subst hjn'; split_ifs with h1 h2
      · change maskHas (maskSet acc j) j = true ↔ _; rw [maskHas_maskSet hacc_n]; simp [h1, h2]
      · rw [hacc_n]; simp; exact fun _ => h2
      · rw [hacc_n]; simp; exact fun h => absurd h h1
    · have hjlt : j < n := by omega
      split_ifs
      · change maskHas (maskSet acc n) j = true ↔ _
        rw [maskHas_maskSet hacc_n, decide_eq_false hjn', Bool.or_false]; exact ih hjlt
      · exact ih hjlt
      · exact ih hjlt

lemma maskSet_lt_two_pow {m t w : ℕ} (hm : m < 2 ^ w) (htw : t < w) (hfalse : maskHas m t = false) :
    maskSet m t < 2 ^ w := by
  unfold maskSet; unfold maskHas at hfalse; simp only [beq_eq_false_iff_ne] at hfalse
  have hdiv : m / 2 ^ t = 2 * (m / 2 ^ (t + 1)) := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
  have hdecomp : m = 2 ^ (t + 1) * (m / 2 ^ (t + 1)) + m % 2 ^ t := by
    have h1 := Nat.div_add_mod m (2 ^ t); rw [hdiv] at h1; rw [Nat.pow_succ] at h1 ⊢; linarith
  have hq_lt : m / 2 ^ (t + 1) < 2 ^ (w - (t + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (t + 1)), ← Nat.pow_add, show w - (t + 1) + (t + 1) = w by omega]; exact hm
  have hr_lt := Nat.mod_lt m (Nat.two_pow_pos t)
  have hmul : 2 ^ (t + 1) * (m / 2 ^ (t + 1) + 1) ≤ 2 ^ w := by
    rw [← show 2 ^ (t + 1) * 2 ^ (w - (t + 1)) = 2 ^ w by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_left _ hq_lt
  rw [hdecomp]; rw [Nat.pow_succ] at hmul ⊢; linarith

lemma winMask_insert_in {b : ℕ} {u w : ℕ} {P : Finset (Fin b)} {t : ℕ}
    (htw : t < w) (htb : u + t < b) (hnot : (⟨u + t, htb⟩ : Fin b) ∉ P) :
    winMask u w (insert ⟨u + t, htb⟩ P) = maskSet (winMask u w P) t := by
  have hfalse : maskHas (winMask u w P) t = false := by
    cases h : maskHas (winMask u w P) t
    · rfl
    · exfalso; exact hnot (maskHas_winMask u w P htw |>.1 h).choose_spec
  refine eq_of_maskHas_eq (winMask_lt u w _) (maskSet_lt_two_pow (winMask_lt u w P) htw hfalse) fun j hj => ?_
  rw [maskHas_maskSet hfalse]; apply Bool.eq_iff_iff.2
  rw [maskHas_winMask u w (insert ⟨u + t, htb⟩ P) hj, Bool.or_eq_true, maskHas_winMask u w P hj, decide_eq_true_eq]
  constructor
  · rintro ⟨hjb, hm⟩; rcases Finset.mem_insert.1 hm with heq | hmP
    · right; have := congrArg Fin.val heq; dsimp only at this; omega
    · left; exact ⟨hjb, hmP⟩
  · rintro (⟨hjb, hmP⟩ | rfl) <;> [exact ⟨hjb, Finset.mem_insert_of_mem hmP⟩; exact ⟨htb, Finset.mem_insert_self ..⟩]

lemma winMask_erase_in {b : ℕ} {u w : ℕ} {Q : Finset (Fin b)} {j : ℕ}
    (hjw : j < w) (hjb : u + j < b) (hmem : (⟨u + j, hjb⟩ : Fin b) ∈ Q) :
    winMask u w (Q.erase ⟨u + j, hjb⟩) = maskClear (winMask u w Q) j := by
  have hins := winMask_insert_in (u := u) (w := w) (P := Q.erase ⟨u + j, hjb⟩) hjw hjb (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hmem] at hins; rw [hins, maskClear_maskSet]

private lemma nthElem_singleton {b : ℕ} (x : Fin b) : nthElem ({x} : Finset (Fin b)) 0 = x.val := by
  unfold nthElem; simp

theorem matchPivot_not_mem {b : ℕ} {P : Finset (Fin b)} {d : Fin b} (hm : matchPivot b P = some d) : d ∉ P := by
  by_cases hs0 : P.card = 0
  · unfold matchPivot at hm; simp [hs0] at hm
  by_cases hs1 : P.card = 1
  · unfold matchPivot at hm; simp only [hs1, one_ne_zero, ↓reduceIte] at hm; split_ifs at hm; cases hm
    rcases Finset.card_eq_one.1 hs1 with ⟨x, rfl⟩
    intro hmem; rw [Finset.mem_singleton] at hmem
    have hv := congrArg Fin.val hmem; simp [nthElem_singleton] at hv
  by_cases hs2 : P.card = 2
  · unfold matchPivot at hm; simp only [hs2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hm
    cases hlu : lookupTable table26 (winMask 0 6 P) with
    | none => rw [hlu] at hm; cases hm
    | some t =>
      rw [hlu] at hm; dsimp only at hm; split_ifs at hm with htb; cases hm
      have ⟨_, _, htw, hnt⟩ := table_entry_props table26_valid hlu
      intro hmem; exact Bool.false_ne_true (hnt.symm.trans ((maskHas_winMask 0 6 P htw).2 ⟨by simpa using htb, by simpa using hmem⟩))
  · unfold matchPivot at hm; simp only [hs0, hs1, hs2, ↓reduceIte] at hm
    cases hlu : lookupTable table410 (winMask (winStart 4 P) 10 P) with
    | none => rw [hlu] at hm; cases hm
    | some t =>
      rw [hlu] at hm; dsimp only at hm; split_ifs at hm with htb; cases hm
      have ⟨_, _, htw, hnt⟩ := table_entry_props table410_valid hlu
      intro hmem; exact Bool.false_ne_true (hnt.symm.trans ((maskHas_winMask (winStart 4 P) 10 P htw).2 ⟨htb, hmem⟩))

lemma matchPivot_gt_prefix {b : ℕ} {P : Finset (Fin b)} {d : Fin b}
    (hs3 : 3 ≤ P.card) (hm : matchPivot b P = some d) : ∀ k < P.card - 4, nthElem P k < d.val := by
  have hs0 : P.card ≠ 0 := by omega
  have hs1 : P.card ≠ 1 := by omega
  have hs2 : P.card ≠ 2 := by omega
  unfold matchPivot at hm; simp only [hs0, hs1, hs2, ↓reduceIte] at hm
  cases hlu : lookupTable table410 (winMask (winStart 4 P) 10 P) with
  | none => rw [hlu] at hm; cases hm
  | some t =>
    rw [hlu] at hm; dsimp only at hm; split_ifs at hm with htb; cases hm
    intro k hk
    have hu : winStart 4 P = nthElem P (P.card - 4 - 1) + 1 := by unfold winStart; simp [show ¬(P.card ≤ 4) by omega]
    dsimp only; rw [hu]
    have hk_len : k < (P.sort (· ≤ ·)).length := by rw [sort_length]; omega
    have hl_len : P.card - 4 - 1 < (P.sort (· ≤ ·)).length := by rw [sort_length]; omega
    have hle : nthElem P k ≤ nthElem P (P.card - 4 - 1) := by
      unfold nthElem; simp only [List.getElem?_eq_getElem hk_len, List.getElem?_eq_getElem hl_len]
      rcases eq_or_lt_of_le (show k ≤ P.card - 4 - 1 by omega) with rfl | hlt
      · exact le_refl _
      · exact (sort_strictMono P k (P.card - 4 - 1) hk_len hl_len hlt).le
    omega

theorem matchPivot_upper_inj {b : ℕ} {P1 P2 : Finset (Fin b)} {d1 d2 : Fin b}
    (hcard : P1.card = P2.card) (h1 : matchPivot b P1 = some d1) (h2 : matchPivot b P2 = some d2)
    (heq : insert d1 P1 = insert d2 P2) : P1 = P2 ∧ d1 = d2 := by
  have hnd1 := matchPivot_not_mem h1; have hnd2 := matchPivot_not_mem h2
  suffices hP : P1 = P2 by subst hP; rw [h1] at h2; exact ⟨rfl, Option.some.inj h2⟩
  by_cases hs0 : P1.card = 0
  · unfold matchPivot at h1; simp [hs0] at h1
  by_cases hs1 : P1.card = 1
  · rcases Finset.card_eq_one.1 hs1 with ⟨x1, rfl⟩; rcases Finset.card_eq_one.1 (hcard.symm.trans hs1) with ⟨x2, rfl⟩
    unfold matchPivot at h1 h2; simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, nthElem_singleton] at h1 h2
    split_ifs at h1 with hb1; cases h1; split_ifs at h2 with hb2; cases h2
    have hm1 := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x1)
    have hm2 := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1a | rfl
    · rcases hm2 with h2a | h2b
      · have v1 := congrArg Fin.val h1a; have v2 := congrArg Fin.val h2a; dsimp only at v1 v2; omega
      · subst h2b; rfl
    · rfl
  by_cases hs2 : P1.card = 2
  · have h2c : P2.card = 2 := hcard.symm.trans hs2
    unfold matchPivot at h1 h2; simp only [hs2, h2c, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h1 h2
    cases hlu1 : lookupTable table26 (winMask 0 6 P1) with
    | none => rw [hlu1] at h1; cases h1
    | some t1 =>
      rw [hlu1] at h1; dsimp only at h1; split_ifs at h1 with hb1; cases h1
      cases hlu2 : lookupTable table26 (winMask 0 6 P2) with
      | none => rw [hlu2] at h2; cases h2
      | some t2 =>
        rw [hlu2] at h2; dsimp only at h2; split_ifs at h2 with hb2; cases h2
        have ⟨_, _, ht1w, _⟩ := table_entry_props table26_valid hlu1
        have ⟨_, _, ht2w, _⟩ := table_entry_props table26_valid hlu2
        have heq_m : maskSet (winMask 0 6 P1) t1 = maskSet (winMask 0 6 P2) t2 := by
          rw [← winMask_insert_in (u := 0) (w := 6) (P := P1) ht1w (by simpa using hb1) (by simpa using hnd1),
            ← winMask_insert_in (u := 0) (w := 6) (P := P2) ht2w (by simpa using hb2) (by simpa using hnd2)]
          convert congrArg (winMask 0 6) heq using 2 <;> simp
        have hd_eq : (⟨t1, hb1⟩ : Fin b) = ⟨t2, hb2⟩ := Fin.ext (table_upper_inj table26_valid table26_upper_unique hlu1 hlu2 heq_m).2
        rw [hd_eq] at heq hnd1
        exact (Finset.erase_insert hnd1).symm.trans ((congrArg (fun S : Finset (Fin b) => S.erase _) heq).trans (Finset.erase_insert hnd2))
  · have hs3 : 3 ≤ P1.card := by omega
    have hpref : ∀ k < P1.card - 4, nthElem P1 k = nthElem P2 k := fun k hk => by
      rw [← nthElem_insert_gt (by omega) (matchPivot_gt_prefix hs3 h1) k hk, heq,
        nthElem_insert_gt (by omega) (matchPivot_gt_prefix (hcard ▸ hs3) h2) k (hcard ▸ hk)]
    have hu_eq : winStart 4 P1 = winStart 4 P2 := by
      unfold winStart; rw [← hcard]; split_ifs
      · rfl
      · exact congrArg (· + 1) (hpref (P1.card - 4 - 1) (by omega))
    set u := winStart 4 P1; unfold matchPivot at h1 h2
    simp only [hs0, hs1, hs2, hcard ▸ hs0, hcard ▸ hs1, hcard ▸ hs2, ↓reduceIte] at h1 h2; rw [← hu_eq] at h2
    cases hlu1 : lookupTable table410 (winMask u 10 P1) with
    | none => rw [hlu1] at h1; cases h1
    | some t1 =>
      rw [hlu1] at h1; dsimp only at h1; split_ifs at h1 with hb1; cases h1
      cases hlu2 : lookupTable table410 (winMask u 10 P2) with
      | none => rw [hlu2] at h2; cases h2
      | some t2 =>
        rw [hlu2] at h2; dsimp only at h2; split_ifs at h2 with hb2; cases h2
        have ⟨_, _, ht1w, _⟩ := table_entry_props table410_valid hlu1
        have ⟨_, _, ht2w, _⟩ := table_entry_props table410_valid hlu2
        have heq_m : maskSet (winMask u 10 P1) t1 = maskSet (winMask u 10 P2) t2 := by
          rw [← winMask_insert_in (u := u) (w := 10) (P := P1) ht1w hb1 hnd1,
            ← winMask_insert_in (u := u) (w := 10) (P := P2) ht2w hb2 hnd2, heq]
        have hd_eq : (⟨u + t1, hb1⟩ : Fin b) = ⟨u + t2, hb2⟩ := Fin.ext (by
          change u + t1 = u + t2; rw [(table_upper_inj table410_valid table410_upper_unique hlu1 hlu2 heq_m).2])
        rw [hd_eq] at heq hnd1
        exact (Finset.erase_insert hnd1).symm.trans ((congrArg (fun S : Finset (Fin b) => S.erase _) heq).trans (Finset.erase_insert hnd2))

private lemma facet_step_eq {b : ℕ} {A B : Finset (Fin b)} {d : Fin b}
    (hc : B.card = A.card) (hd : d ∉ B) (hsub : A ⊆ insert d B) (_hne : A ≠ B) :
    ∃ x ∈ insert d B, A = (insert d B).erase x := by
  have hcard_ins : (insert d B).card = A.card + 1 := by rw [Finset.card_insert_of_notMem hd, hc]
  have hcard_sdiff : (insert d B \ A).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]; omega
  rcases Finset.card_eq_one.1 hcard_sdiff with ⟨x, hx⟩
  have hx_mem := Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)
  refine ⟨x, hx_mem.1, ?_⟩; ext y; simp only [Finset.mem_erase]
  refine ⟨fun hyA => ⟨fun hyx => hx_mem.2 (hyx ▸ hyA), hsub hyA⟩, fun ⟨hyne, hyI⟩ => by
    by_contra hyA; have := Finset.mem_sdiff.2 ⟨hyI, hyA⟩; rw [hx, Finset.mem_singleton] at this; exact hyne this⟩

private lemma matchPivot_window_contra {b : ℕ} {P1 P2 P3 : Finset (Fin b)} {d1 d2 d3 : Fin b}
    (h12 : P2 ⊆ insert d1 P1) (h23 : P3 ⊆ insert d2 P2) (h31 : P1 ⊆ insert d3 P3)
    (hne12 : P2 ≠ P1) (hne23 : P3 ≠ P2) (hne31 : P1 ≠ P3)
    (hnd1 : d1 ∉ P1) (hnd2 : d2 ∉ P2) (hnd3 : d3 ∉ P3)
    {x1 x2 x3 : Fin b} (hx1I : x1 ∈ insert d1 P1) (hP2_eq : P2 = (insert d1 P1).erase x1)
    (hx2I : x2 ∈ insert d2 P2) (hP3_eq : P3 = (insert d2 P2).erase x2)
    (hx3I : x3 ∈ insert d3 P3) (hP1_eq : P1 = (insert d3 P3).erase x3)
    (m w : ℕ) (tbl : List (ℕ × ℕ)) (u t1 t2 t3 : ℕ)
    (hval : checkTableValid m w tbl = true) (htri : checkNoTri w tbl = true)
    (hl1 : lookupTable tbl (winMask u w P1) = some t1)
    (hl2 : lookupTable tbl (winMask u w P2) = some t2)
    (hl3 : lookupTable tbl (winMask u w P3) = some t3)
    (hb1 : u + t1 < b) (hb2 : u + t2 < b) (hb3 : u + t3 < b)
    (hd1 : d1 = ⟨u + t1, hb1⟩) (hd2 : d2 = ⟨u + t2, hb2⟩) (hd3 : d3 = ⟨u + t3, hb3⟩)
    (hpref_eq : ∀ z : Fin b, z.val < u → (z ∈ P1 ↔ z ∈ P2) ∧ (z ∈ P2 ↔ z ∈ P3)) : False := by
  have ⟨_, _, ht1w, _⟩ := table_entry_props hval hl1; have ⟨_, _, ht2w, _⟩ := table_entry_props hval hl2
  have ⟨_, _, ht3w, _⟩ := table_entry_props hval hl3
  have htail : ∀ {A B : Finset (Fin b)} {d : Fin b} {t : ℕ} {hb : u + t < b},
      B ⊆ insert d A → d = ⟨u + t, hb⟩ → t < w → ∀ z : Fin b, u + w ≤ z.val → z ∈ B → z ∈ A := by
    intro A B d t hb hAB hd _ z hz hzB
    rcases Finset.mem_insert.1 (hAB hzB) with rfl | hzA
    · rw [hd] at hz; dsimp only at hz; omega
    · exact hzA
  have ht12 := htail h12 hd1 ht1w; have ht23 := htail h23 hd2 ht2w; have ht31 := htail h31 hd3 ht3w
  have htail_eq : ∀ z : Fin b, u + w ≤ z.val → (z ∈ P1 ↔ z ∈ P2) ∧ (z ∈ P2 ↔ z ∈ P3) := fun z hz =>
    ⟨⟨fun h => ht23 z hz (ht31 z hz h), ht12 z hz⟩, ⟨fun h => ht31 z hz (ht12 z hz h), ht23 z hz⟩⟩
  have hx_in_win : ∀ {A B : Finset (Fin b)} {d x : Fin b},
      (∀ z : Fin b, z.val < u → (z ∈ A ↔ z ∈ B)) → (∀ z : Fin b, u + w ≤ z.val → (z ∈ A ↔ z ∈ B)) →
      u ≤ d.val → d.val < u + w → x ∈ insert d B → A = (insert d B).erase x → u ≤ x.val ∧ x.val < u + w := by
    intro A B d x hlo hhi hdu hdw hxI hAeq
    have hxnotA : x ∉ A := by rw [hAeq]; exact Finset.notMem_erase _ _
    refine ⟨?_, ?_⟩ <;> by_contra hbad <;> push Not at hbad
    · exact hxnotA ((hlo x hbad).2 ((Finset.mem_insert.1 hxI).resolve_left (fun h => by rw [h] at hbad; omega)))
    · exact hxnotA ((hhi x hbad).2 ((Finset.mem_insert.1 hxI).resolve_left (fun h => by rw [h] at hbad; omega)))
  have hlo12 : ∀ z : Fin b, z.val < u → (z ∈ P2 ↔ z ∈ P1) := fun z hz => (hpref_eq z hz).1.symm
  have hhi12 : ∀ z : Fin b, u + w ≤ z.val → (z ∈ P2 ↔ z ∈ P1) := fun z hz => (htail_eq z hz).1.symm
  have hlo23 : ∀ z : Fin b, z.val < u → (z ∈ P3 ↔ z ∈ P2) := fun z hz => (hpref_eq z hz).2.symm
  have hhi23 : ∀ z : Fin b, u + w ≤ z.val → (z ∈ P3 ↔ z ∈ P2) := fun z hz => (htail_eq z hz).2.symm
  have hlo31 : ∀ z : Fin b, z.val < u → (z ∈ P1 ↔ z ∈ P3) := fun z hz => (hpref_eq z hz).1.trans (hpref_eq z hz).2
  have hhi31 : ∀ z : Fin b, u + w ≤ z.val → (z ∈ P1 ↔ z ∈ P3) := fun z hz => (htail_eq z hz).1.trans (htail_eq z hz).2
  have ⟨hx1l, hx1h⟩ := hx_in_win hlo12 hhi12 (by rw [hd1]; dsimp only; omega) (by rw [hd1]; dsimp only; omega) hx1I hP2_eq
  have ⟨hx2l, hx2h⟩ := hx_in_win hlo23 hhi23 (by rw [hd2]; dsimp only; omega) (by rw [hd2]; dsimp only; omega) hx2I hP3_eq
  have ⟨hx3l, hx3h⟩ := hx_in_win hlo31 hhi31 (by rw [hd3]; dsimp only; omega) (by rw [hd3]; dsimp only; omega) hx3I hP1_eq
  have hmask_ne : ∀ {A B : Finset (Fin b)}, (∀ z : Fin b, z.val < u → (z ∈ A ↔ z ∈ B)) →
      (∀ z : Fin b, u + w ≤ z.val → (z ∈ A ↔ z ∈ B)) → A ≠ B → winMask u w A ≠ winMask u w B := by
    intro A B hlo hhi hne heqm; apply hne; ext z
    by_cases hz1 : z.val < u; · exact hlo z hz1
    · by_cases hz2 : u + w ≤ z.val; · exact hhi z hz2
      · have hjw : z.val - u < w := by omega
        have hzb : u + (z.val - u) < b := by omega
        have hzeq : (⟨u + (z.val - u), hzb⟩ : Fin b) = z := Fin.ext (by change u + (z.val - u) = z.val; omega)
        have hmA := maskHas_winMask u w A hjw; have hmB := maskHas_winMask u w B hjw; rw [heqm] at hmA
        exact ⟨fun hzA => hzeq ▸ (hmB.1 (hmA.2 ⟨hzb, hzeq.symm ▸ hzA⟩)).choose_spec,
          fun hzB => hzeq ▸ (hmA.1 (hmB.2 ⟨hzb, hzeq.symm ▸ hzB⟩)).choose_spec⟩
  set j1 := x1.val - u; set j2 := x2.val - u; set j3 := x3.val - u
  have hj1w : j1 < w := by omega
  have hj2w : j2 < w := by omega
  have hj3w : j3 < w := by omega
  have hj1b : u + j1 < b := by omega
  have hj2b : u + j2 < b := by omega
  have hj3b : u + j3 < b := by omega
  have hx1e : (⟨u + j1, hj1b⟩ : Fin b) = x1 := Fin.ext (by change u + j1 = x1.val; omega)
  have hx2e : (⟨u + j2, hj2b⟩ : Fin b) = x2 := Fin.ext (by change u + j2 = x2.val; omega)
  have hx3e : (⟨u + j3, hj3b⟩ : Fin b) = x3 := Fin.ext (by change u + j3 = x3.val; omega)
  have hw1 : winMask u w (insert d1 P1) = maskSet (winMask u w P1) t1 := by rw [hd1]; exact winMask_insert_in ht1w hb1 (hd1 ▸ hnd1)
  have hw2 : winMask u w (insert d2 P2) = maskSet (winMask u w P2) t2 := by rw [hd2]; exact winMask_insert_in ht2w hb2 (hd2 ▸ hnd2)
  have hw3 : winMask u w (insert d3 P3) = maskSet (winMask u w P3) t3 := by rw [hd3]; exact winMask_insert_in ht3w hb3 (hd3 ▸ hnd3)
  exact table_no_tri_sound hval htri hl1 hl2 hl3
    (hmask_ne hlo12 hhi12 hne12) (hmask_ne hlo23 hhi23 hne23) (hmask_ne hlo31 hhi31 hne31)
    hj1w hj2w hj3w
    (hw1 ▸ (maskHas_winMask u w _ hj1w).2 ⟨hj1b, hx1e.symm ▸ hx1I⟩)
    (by rw [hP2_eq, ← hw1, ← hx1e]; exact winMask_erase_in hj1w hj1b (hx1e.symm ▸ hx1I))
    (hw2 ▸ (maskHas_winMask u w _ hj2w).2 ⟨hj2b, hx2e.symm ▸ hx2I⟩)
    (by rw [hP3_eq, ← hw2, ← hx2e]; exact winMask_erase_in hj2w hj2b (hx2e.symm ▸ hx2I))
    (hw3 ▸ (maskHas_winMask u w _ hj3w).2 ⟨hj3b, hx3e.symm ▸ hx3I⟩)
    (by rw [hP1_eq, ← hw3, ← hx3e]; exact winMask_erase_in hj3w hj3b (hx3e.symm ▸ hx3I))

theorem matchPivot_no_six_cycle {b : ℕ} {P1 P2 P3 : Finset (Fin b)} {d1 d2 d3 : Fin b}
    (hc12 : P1.card = P2.card) (hc23 : P2.card = P3.card)
    (h1 : matchPivot b P1 = some d1) (h2 : matchPivot b P2 = some d2) (h3 : matchPivot b P3 = some d3)
    (h12 : P2 ⊆ insert d1 P1) (h23 : P3 ⊆ insert d2 P2) (h31 : P1 ⊆ insert d3 P3)
    (hne12 : P2 ≠ P1) (hne23 : P3 ≠ P2) (hne31 : P1 ≠ P3) : False := by
  have hnd1 := matchPivot_not_mem h1; have hnd2 := matchPivot_not_mem h2; have hnd3 := matchPivot_not_mem h3
  by_cases hs0 : P1.card = 0; · unfold matchPivot at h1; simp [hs0] at h1
  by_cases hs1 : P1.card = 1
  · rcases Finset.card_eq_one.1 hs1 with ⟨x1, rfl⟩; rcases Finset.card_eq_one.1 (hc12.symm.trans hs1) with ⟨x2, rfl⟩
    rcases Finset.card_eq_one.1 (hc23.symm.trans (hc12.symm.trans hs1)) with ⟨x3, rfl⟩
    unfold matchPivot at h1 h2 h3; simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, nthElem_singleton] at h1 h2 h3
    split_ifs at h1; cases h1; split_ifs at h2; cases h2; split_ifs at h3; cases h3
    have step : ∀ {a c : Fin b} {hc : a.val + 1 < b},
        ({c} : Finset (Fin b)) ⊆ insert ⟨a.val + 1, hc⟩ {a} → ({c} : Finset (Fin b)) ≠ {a} → c.val = a.val + 1 := by
      intro a c _ hsub hne
      rcases Finset.mem_insert.1 (hsub (Finset.mem_singleton_self c)) with h | h
      · exact congrArg Fin.val h
      · rw [Finset.mem_singleton] at h; subst h; exact absurd rfl hne
    have s12 := step h12 hne12; have s23 := step h23 hne23; have s31 := step h31 hne31; omega
  rcases facet_step_eq hc12 hnd1 h12 hne12 with ⟨x1, hx1I, hP2_eq⟩
  rcases facet_step_eq hc23 hnd2 h23 hne23 with ⟨x2, hx2I, hP3_eq⟩
  rcases facet_step_eq (hc12.trans hc23).symm hnd3 h31 hne31 with ⟨x3, hx3I, hP1_eq⟩
  by_cases hs2 : P1.card = 2
  · have hc2 : P2.card = 2 := hc12.symm.trans hs2; have hc3 : P3.card = 2 := hc23.symm.trans hc2
    unfold matchPivot at h1 h2 h3
    simp only [hs2, hc2, hc3, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at h1 h2 h3
    cases hl1 : lookupTable table26 (winMask 0 6 P1) with
    | none => rw [hl1] at h1; cases h1
    | some t1 =>
      rw [hl1] at h1; dsimp only at h1; split_ifs at h1 with hb1; cases h1
      cases hl2 : lookupTable table26 (winMask 0 6 P2) with
      | none => rw [hl2] at h2; cases h2
      | some t2 =>
        rw [hl2] at h2; dsimp only at h2; split_ifs at h2 with hb2; cases h2
        cases hl3 : lookupTable table26 (winMask 0 6 P3) with
        | none => rw [hl3] at h3; cases h3
        | some t3 =>
          rw [hl3] at h3; dsimp only at h3; split_ifs at h3 with hb3; cases h3
          exact matchPivot_window_contra h12 h23 h31 hne12 hne23 hne31 hnd1 hnd2 hnd3 hx1I hP2_eq hx2I hP3_eq hx3I hP1_eq
            2 6 table26 0 t1 t2 t3 table26_valid table26_no_tri hl1 hl2 hl3
            (by simpa using hb1) (by simpa using hb2) (by simpa using hb3)
            (Fin.ext (by simp)) (Fin.ext (by simp)) (Fin.ext (by simp)) (fun z hz => by omega)
  · have hs3 : 3 ≤ P1.card := by omega
    have hgt1 := matchPivot_gt_prefix hs3 h1; have hgt2 := matchPivot_gt_prefix (hc12 ▸ hs3) h2
    have hgt3 := matchPivot_gt_prefix (hc23 ▸ hc12 ▸ hs3) h3
    have hpref_const : ∀ k < P1.card - 4, nthElem P1 k = nthElem P2 k ∧ nthElem P2 k = nthElem P3 k := fun k hk => by
      have h12' : nthElem P1 k ≤ nthElem P2 k := by rw [← nthElem_insert_gt (by omega) hgt1 k hk]; exact nthElem_mono_subset h12 (by omega)
      have h23' : nthElem P2 k ≤ nthElem P3 k := by rw [← nthElem_insert_gt (by omega) hgt2 k (by omega)]; exact nthElem_mono_subset h23 (by omega)
      have h31' : nthElem P3 k ≤ nthElem P1 k := by rw [← nthElem_insert_gt (by omega) hgt3 k (by omega)]; exact nthElem_mono_subset h31 (by omega)
      omega
    have hu12 : winStart 4 P1 = winStart 4 P2 := by
      unfold winStart; rw [← hc12]; split_ifs
      · rfl
      · exact congrArg (· + 1) (hpref_const (P1.card - 4 - 1) (by omega)).1
    have hu23 : winStart 4 P2 = winStart 4 P3 := by
      unfold winStart; rw [← hc23, ← hc12]; split_ifs
      · rfl
      · exact congrArg (· + 1) (hpref_const (P1.card - 4 - 1) (by omega)).2
    set u := winStart 4 P1
    have hpref_mem : ∀ z : Fin b, z.val < u → (z ∈ P1 ↔ z ∈ P2) ∧ (z ∈ P2 ↔ z ∈ P3) := fun z hz => by
      have hnotle : ¬(P1.card ≤ 4) := fun hle => by unfold u winStart at hz; simp [hle] at hz
      have hu_eq : u = nthElem P1 (P1.card - 4 - 1) + 1 := by unfold u winStart; simp [hnotle]
      have char_lt : ∀ (P : Finset (Fin b)) (_ : P.card = P1.card)
          (heqP : ∀ k < P1.card - 4, nthElem P k = nthElem P1 k),
          z ∈ P ↔ ∃ k < P1.card - 4, z.val = nthElem P1 k := fun P _ heqP => by
        constructor
        · intro hzP; rcases List.mem_iff_getElem.1 ((mem_sort_iff P z).2 hzP) with ⟨k, hk, hkz⟩
          have hklt : k < P1.card - 4 := by
            by_contra hge; push Not at hge
            have hlast : P1.card - 4 - 1 < (P.sort (· ≤ ·)).length := by rw [sort_length]; omega
            have hle_z : nthElem P1 (P1.card - 4 - 1) < z.val := by
              rw [← heqP (P1.card - 4 - 1) (by omega)]; unfold nthElem; rw [List.getElem?_eq_getElem hlast, ← hkz]
              exact sort_strictMono P (P1.card - 4 - 1) k hlast hk (by omega)
            omega
          exact ⟨k, hklt, by rw [← heqP k hklt]; unfold nthElem; rw [List.getElem?_eq_getElem hk, hkz]⟩
        · rintro ⟨k, hk, hzv⟩; have hkl : k < (P.sort (· ≤ ·)).length := by rw [sort_length]; omega
          have hval : ((P.sort (· ≤ ·))[k]'hkl).val = z.val := by rw [hzv, ← heqP k hk]; unfold nthElem; rw [List.getElem?_eq_getElem hkl]
          exact Fin.ext hval ▸ sort_getElem_mem P hkl
      have c1 := char_lt P1 rfl (fun _ _ => rfl)
      have c2 := char_lt P2 hc12.symm (fun k hk => (hpref_const k hk).1.symm)
      have c3 := char_lt P3 (hc23.symm.trans hc12.symm) (fun k hk => ((hpref_const k hk).1.trans (hpref_const k hk).2).symm)
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
    unfold matchPivot at h1 h2 h3
    simp only [hs0, hs1, hs2, hc12 ▸ hs0, hc12 ▸ hs1, hc12 ▸ hs2,
      hc23 ▸ hc12 ▸ hs0, hc23 ▸ hc12 ▸ hs1, hc23 ▸ hc12 ▸ hs2, ↓reduceIte] at h1 h2 h3
    rw [← hu12] at h2; rw [← hu23, ← hu12] at h3
    cases hl1 : lookupTable table410 (winMask u 10 P1) with
    | none => rw [hl1] at h1; cases h1
    | some t1 =>
      rw [hl1] at h1; dsimp only at h1; split_ifs at h1 with hb1; cases h1
      cases hl2 : lookupTable table410 (winMask u 10 P2) with
      | none => rw [hl2] at h2; cases h2
      | some t2 =>
        rw [hl2] at h2; dsimp only at h2; split_ifs at h2 with hb2; cases h2
        cases hl3 : lookupTable table410 (winMask u 10 P3) with
        | none => rw [hl3] at h3; cases h3
        | some t3 =>
          rw [hl3] at h3; dsimp only at h3; split_ifs at h3 with hb3; cases h3
          exact matchPivot_window_contra h12 h23 h31 hne12 hne23 hne31 hnd1 hnd2 hnd3 hx1I hP2_eq hx2I hP3_eq hx3I hP1_eq
            4 10 table410 u t1 t2 t3 table410_valid table410_no_tri hl1 hl2 hl3 hb1 hb2 hb3 rfl rfl rfl hpref_mem

end

end C4aCapSet
