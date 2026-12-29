module

public import Mott.Route

/-! # Product kernels carrying a finite marked coordinate alongside a canonical background -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
  [Fintype I] [DecidableEq I] {p n m k K : ℕ} {R : Record S A}

abbrev Joint (I S : Type) (p : ℕ) := Matrix (I × Config S p) (I × Config S p) ℝ

def entry (H : Joint I S p) (i j : I) : LabelKernel S p :=
  Matrix.of fun x y => H (i,x) (j,y)

def Symmetric (H : Joint I S p) := ∀ i j, Anonymous (entry H i j)

def project (H : Joint I S p) : Matrix (I × Occ S p) (I × Occ S p) ℝ :=
  Matrix.of fun x y => forgetWire (entry H x.1 y.1) x.2 y.2

def decorate (R : Record S A) (D : A → Matrix I I ℝ) (p : ℕ) :
    Matrix (I × Occ S p) (I × Occ S p) ℝ :=
  Matrix.of fun x y => ∑ a, R.part x.2 y.2 a * D a x.1 y.1

omit [DecidableEq S] [DecidableEq I] in
theorem entry_mul (H J : Joint I S p) (i j : I) :
    entry (H*J) i j = ∑ l, entry H i l * entry J l j := by
  ext x y
  simp only [entry,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]

omit [DecidableEq S] [DecidableEq I] in
theorem Symmetric.mul {H J : Joint I S p} (hH : Symmetric H) (hJ : Symmetric J) :
    Symmetric (H*J) := by
  intro i j
  rw [entry_mul]
  intro x y τ
  simp only [Matrix.sum_apply]
  exact sum_congr rfl fun l _ => ((hH i l).mul (hJ l j)) x y τ

omit [DecidableEq I] in
theorem project_mul (H : Joint I S p) {J : Joint I S p} (hJ : Symmetric J) :
    project (H*J) = project H * project J := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [project,of_apply,Matrix.mul_apply,Fintype.sum_prod_type,entry_mul]
  rw [forgetWire_apply]
  simp only [Matrix.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← forgetWire_apply,forgetWire_mul _ (hJ l j),Matrix.mul_apply]

theorem Symmetric.pow {H : Joint I S p} (h : Symmetric H) (n : ℕ) :
    Symmetric (H^(n+1)) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem project_pow {H : Joint I S p} (h : Symmetric H) (n : ℕ) :
    project (H^(n+1)) = project H ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ (project H),project_mul _ h,ih]

end Mott.Tags

