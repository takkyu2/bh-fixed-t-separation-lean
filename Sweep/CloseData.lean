module

public import Sweep.ProbeLaw
public import Sweep.ShellPrice

/-! # Weights and spatial gauges for comparing two charged polymer gases -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def extent (S : Finset V) (k : ℤ) (j : ℝ) :=
  tax S * qcost k * Real.exp j

omit [DecidableEq V] [Fintype V] in
theorem cost_le_extent (S : Finset V) (k : ℤ) {j : ℝ} (hj : 0 ≤ j) :
    qcost k ≤ extent S k j :=
  (le_mul_of_one_le_left (qcost_pos k).le (tax_one S)).trans
    (le_mul_of_one_le_right (mul_pos (tax_pos _) (qcost_pos _)).le
      (Real.one_le_exp_iff.mpr hj))

omit [DecidableEq V] [Fintype V] in
theorem exp_le_extent (S : Finset V) (k : ℤ) (j : ℝ) : Real.exp j ≤ extent S k j :=
  le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le
    (tax_one S) (qcost_one k))

omit [Fintype V] in
theorem extent_insert (hx : x ∉ S) (k : ℤ) (j : ℝ) :
    extent (insert x S) k j = 11/10 * extent S k j := by
  unfold extent
  rw [tax_insert hx]
  ring

omit [Fintype V] [DecidableEq Ω] [Fintype Ω] in
theorem extent_union (S : Finset V) (Q : Ω → ℤ) (k : ℤ) (j : ℝ) (p : Ω) :
    extent (S ∪ F.ban p) (k - Q p) (j + F.size p) ≤ extent S k j * F.expenses Q p := by
  unfold extent expenses
  rw [Real.exp_add]
  have h := mul_le_mul (tax_union S (F.ban p)) (qcost_sub k (Q p)) (qcost_pos _).le
    (mul_pos (tax_pos _) (tax_pos _)).le
  exact (mul_le_mul_of_nonneg_right h (mul_pos (Real.exp_pos j) (Real.exp_pos (F.size p))).le).trans_eq
    (by ring)

def Profile (r : V → ℝ) :=
  ∀ p ∈ F.objects univ, ∀ x ∈ F.supp p, ∀ y ∈ F.ban p, r y ≤ r x + F.size p

def shield (w w' : Ω → ℝ) (Q : Ω → ℤ) (p : Ω) :=
  max (w p) (w' p) * qcost (Q p)

structure Close (w w' : Ω → ℝ) (Q : Ω → ℤ) (t t' : ℤ → ℝ) (r : V → ℝ) (ε : ℝ) : Prop where
  left : ∀ p, 0 ≤ w p
  right : ∀ p, 0 ≤ w' p
  narrow : F.Narrow (shield w w' Q) Q
  target : ∀ k, 0 ≤ t k
  other : ∀ k, 0 ≤ t' k
  unit : ∀ k, F.read w' Q t' ∅ k (fun _ => 1) = 1
  error : 0 ≤ ε
  initial : ∀ k, |F.read w Q t ∅ k (fun _ => 1) - 1| ≤ ε*qcost k
  profile : F.Profile r
  mismatch : ∀ p ∈ F.objects univ, ∀ x ∈ F.supp p,
    |w p - w' p| ≤ ε * Real.exp (r x + F.size p) * shield w w' Q p

def gap (w w' : Ω → ℝ) (Q : Ω → ℤ) (t t' : ℤ → ℝ) (S : Finset V)
    (k : ℤ) (f : Finset Ω → ℝ) :=
  |F.read w Q t S k f - F.read w' Q t' S k f|

end Mott.Catalogue

