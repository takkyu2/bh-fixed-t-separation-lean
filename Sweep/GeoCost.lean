module

public import Mathlib

/-! # Seven-step certificate for geodesics on the cubic lattice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


/-- Axes are paired in the order +x, -x, +y, -y, +z, -z. -/
abbrev Dir := Fin 6

def six (f : Dir → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def base : ℕ := 20000

def move (x : ℕ) (d : Dir) : ℕ :=
  if d.val == 0 then x + 1 else if d.val == 1 then x - 1 else
  if d.val == 2 then x + 32 else if d.val == 3 then x - 32 else
  if d.val == 4 then x + 1024 else x - 1024

def nextTo (x y : ℕ) : Bool :=
  let z := (x-y) + (y-x)
  z == 1 || z == 32 || z == 1024

/-- The vertex at which the new step lands is at the origin.
The word points from that vertex back along the path. -/
def scan (x : ℕ) : List Dir → List ℕ
  | [] => []
  | d :: w => move x d :: scan (move x d) w

def common (xs : List ℕ) (k : ℕ) (d : Dir) : Bool :=
  match xs[k-1]? with
  | none => false
  | some y => nextTo (move base d) y && !(xs.take k).contains (move base d)

def nearCount (xs : List ℕ) (k : ℕ) :=
  six fun d => (common xs k d).toNat

def unit : ℕ := 100000

def middle (xs : List ℕ) (k c : ℕ) :=
  let n := nearCount xs k
  c^n * unit^(6-n)

def chord (xs : List ℕ) (k c : ℕ) :=
  match xs[k-1]? with
  | none => unit
  | some y => if nextTo base y then c else unit

def numerator (xs : List ℕ) : ℕ :=
  if xs.contains base then 0 else
    2 * middle xs 2 97531 * middle xs 4 96800 * middle xs 6 96800 * middle xs 8 96800 *
      chord xs 3 81766 * chord xs 5 87262 * chord xs 7 93126

def denominator := 9 * unit^27

/-- Move the newest signed direction to the first place, preserving the
relative order and signs of the two remaining pairs. -/
def permute (d u : Dir) : Dir :=
  if u.val / 2 == d.val / 2 then
    if u.val == d.val then 0 else 1
  else if h : u.val / 2 < d.val / 2 then ⟨u.val + 2, by omega⟩ else u

def advance (d : Dir) (w : List Dir) := (0 : Dir) :: (w.take 6).map (permute d)

structure Row where
  word : List Dir
  value : ℕ
  jump : Dir → ℕ

abbrev Table := ℕ → Row

def price (w : List Dir) (d : Dir) := numerator (scan base (d :: w))

def debit (t : Table) (N : ℕ) (s : Row) (d : Dir) :=
  let p := price s.word d
  let j := s.jump d
  if p == 0 then 0
  else if j < N && (t j).word == advance d s.word then p * (t j).value
  else denominator * s.value

def checkRow (t : Table) (N i : ℕ) : Bool :=
  let s := t i
  0 < s.value && 10000 * six (debit t N s) ≤ 9999 * denominator * s.value

def batch (t : Table) (N a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkRow t N (a+n) && batch t N a n

def jumps (a b c d e f : ℕ) (i : Dir) : ℕ :=
  if i.val == 0 then a else if i.val == 1 then b else
  if i.val == 2 then c else if i.val == 3 then d else if i.val == 4 then e else f

end Sweep.Geo
