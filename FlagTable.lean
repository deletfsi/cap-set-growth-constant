module
public import FlagPrefix
@[expose] public section
namespace C4aCapSet.Flag.Table
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/- Mixed radix 2,5,5,2,2. Digits 0 through 4 in a plane denote zero,
   first line, second line, diagonal and whole plane. The outgoing mask
   has 1,3,3,1,1 slots for the five blocks. On a line in a plane only the
   first outgoing slot is used, since the extension is unique. -/
def outgoing : Array ℕ := #[
  1, 10, 2, 2, 48, 80, 2, 2, 48, 80, 1, 16, 16, 16, 128, 256, 16, 128, 16, 0,
  1, 10, 16, 128, 1, 2, 16, 2, 256, 0, 1, 16, 1, 16, 2, 256, 1, 128, 16, 0,
  4, 12, 128, 0, 128, 0, 128, 0, 0, 0, 1, 10, 2, 2, 96, 2, 2, 32, 80, 0,
  1, 6, 0, 0, 256, 0, 256, 0, 0, 0, 1, 16, 2, 0, 1, 0, 2, 0, 0, 0,
  1, 6, 256, 0, 256, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 10, 2, 2, 48, 32, 2, 2, 128, 0, 1, 10, 16, 0, 2, 0, 2, 0, 0, 0,
  1, 16, 1, 0, 16, 0, 16, 0, 0, 0, 1, 10, 2, 0, 2, 0, 16, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 10, 48, 0, 1, 0, 96, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

def idx (p i : ℕ) : ℕ := match i with
  | 0 => p % 2
  | 1 => p / 2 % 5
  | 2 => p / 10 % 5
  | 3 => p / 50 % 2
  | _ => p / 100 % 2
def width (i : ℕ) := if i == 1 || i == 2 then 2 else 1
def dim (p i : ℕ) := match idx p i with
  | 0 => 0
  | 4 => 2
  | _ => 1
def block (d : ℕ) := if d == 0 then 0 else if d < 4 then 1 else if d < 7 then 2 else d - 4
def base (j : ℕ) := #[0,1,4,7,8].getD j 0
def rise (p d : ℕ) :=
  let i := block d
  let e := idx p i
  let higher := if e == 0 then d - base i + 1 else 4
  p + (higher - e) * #[1,2,10,50,100].getD i 0
def rank (p : ℕ) := dim p 0 + dim p 1 + dim p 2 + dim p 3 + dim p 4
def valid (p d : ℕ) : Bool :=
  let j := block d
  dim p j < width j && (idx p j == 0 || d == base j)
def hit (p d : ℕ) := (outgoing.getD p 0).testBit d
def directions := List.range 9
def selected (p : ℕ) := directions.filter (hit p)
def goodRow (p : ℕ) : Bool :=
  let s := selected p
  outgoing.getD p 0 < 512 && s.length ≤ 2 &&
    s.all fun d => rank p ≤ 3 && valid p d && s.all (fun e => block d == block e)
def arc (p x y : ℕ) : Bool :=
  x != y && hit (rise p x) (if block x == block y then base (block y) else y)
def checkGraph (p : ℕ) : Bool :=
  if rank p > 2 then true else
  let u := directions.filter (valid p)
  u.all fun x => u.all fun y =>
    !(arc p x y) ||
      ((block x == block y || !(arc p y x)) &&
       u.all fun z => !(arc p y z && arc p z x))

def freeBits (p i : ℕ) := width i - dim p i
def afterBlock (p i : ℕ) := ((List.range 5).map fun j => if i < j then freeBits p j else 0).sum
def shear (p : ℕ) := ((List.range 5).map fun i => dim p i * afterBlock p i).sum
def surj (r : ℕ) := #[1,7,42,168].getD r 0
def cost (p d : ℕ) := 2^(shear p + afterBlock p (block d) + rank p) * surj (rank p)
def mass := ((List.range 200).map fun p => ((selected p).map (cost p)).sum).sum

theorem rows_ok : (List.range 200).all goodRow = true := by decide +kernel
theorem mass_ok : mass = 90979456 := by decide +kernel
theorem edge_count : ((List.range 200).map fun p => (selected p).length).sum = 114 := by decide +kernel
theorem graphs_ok : (List.range 200).all checkGraph = true := by decide +kernel
theorem numeric_density : (mass : ℝ) / (2:ℝ)^28 = windowDensity := by
  rw [mass_ok]
  norm_num [windowDensity]
#print axioms rows_ok
#print axioms graphs_ok
#print axioms numeric_density
end C4aCapSet.Flag.Table
