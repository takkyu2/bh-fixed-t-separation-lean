module

public import Sweep.Model
public import Mott.Gibbs

/-! # Triangular matrix for two ordered insertions in the exact exponential -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


abbrev Trio (X : Type) := Matrix (Fin 3 × X) (Fin 3 × X) ℝ

def triple (A J : Matrix X X ℝ) : Trio X :=
  .of fun x y => if x.1 = y.1 then A x.2 y.2 else
    if x.1.val + 1 = y.1.val then J x.2 y.2 else 0

def corner (i : Fin 3) (D : Trio X) : Matrix X X ℝ :=
  .of fun x y => D (i,x) (2,y)

omit [Fintype X] in
theorem triple_shift (A J : Matrix X X ℝ) (c : ℝ) :
    triple (A + c • (1 : Matrix X X ℝ)) J = triple A J + c • (1 : Trio X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [triple,Matrix.one_apply,h]

omit [DecidableEq X] in
theorem end_step (A J : Matrix X X ℝ) (D : Trio X) :
    corner 2 (triple A J * D) = A * corner 2 D := by
  ext x y
  simp [corner,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,triple]

omit [DecidableEq X] in
theorem first_step (A J : Matrix X X ℝ) (D : Trio X) :
    corner 1 (triple A J * D) = A * corner 1 D + J * corner 2 D := by
  ext x y
  simp [corner,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,triple]

omit [DecidableEq X] in
theorem second_step (A J : Matrix X X ℝ) (D : Trio X) :
    corner 0 (triple A J * D) = A * corner 0 D + J * corner 1 D := by
  ext x y
  simp [corner,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,triple]

theorem corner_end (A J : Matrix X X ℝ) (n : ℕ) :
    corner 2 (triple A J ^ n) = A ^ n := by
  induction n with
  | zero => ext; simp [corner,Matrix.one_apply]
  | succ n ih => rw [pow_succ',end_step,ih,pow_succ']

omit [Fintype X] in
theorem corner_empty (i : Fin 3) (hi : i ≠ 2) :
    corner i (1 : Trio X) = 0 := by
  ext; simp [corner,hi]

end Sweep.Current
