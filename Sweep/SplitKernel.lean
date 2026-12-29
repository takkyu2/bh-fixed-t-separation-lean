module

public import Sweep.Penalty

/-! # Separating the kernel of one noninteracting label -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] (e : X × Y ≃ Z)

def axisBlock (f : Y → Matrix X X ℝ) : Matrix Z Z ℝ :=
  .of fun a b => if (e.symm a).2 = (e.symm b).2 then
    f (e.symm a).2 (e.symm a).1 (e.symm b).1 else 0

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
@[simp]
theorem axisBlock_entry (f : Y → Matrix X X ℝ) (a b : X) (x y : Y) :
    axisBlock e f (e (a,x)) (e (b,y)) = if x = y then f x a b else 0 := by
  simp [axisBlock]

theorem axisBlock_pow (f : Y → Matrix X X ℝ) (a b : X) (x y : Y) (n : ℕ) :
    (axisBlock e f ^ n) (e (a,x)) (e (b,y)) = if x = y then (f x ^ n) a b else 0 := by
  induction n generalizing b y with
  | zero =>
    by_cases hx : x = y
    · simp [Matrix.one_apply,hx]
    simp [hx]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
    simp only [ih,axisBlock_entry,ite_mul,zero_mul]
    by_cases hx : x = y
    · simp [hx]
    simp [hx]

theorem axisBlock_heat (f : Y → Matrix X X ℝ) (a b : X) (x y : Y) :
    exp (axisBlock e f) (e (a,x)) (e (b,y)) = if x = y then exp (f x) a b else 0 := by
  rw [← (Mott.matrix_series_entry _ _ _).tsum_eq,← (Mott.matrix_series_entry (f x) a b).tsum_eq]
  by_cases hx : x = y <;> simp [axisBlock_pow,hx]

def other (e : X × Y ≃ Z) := (Equiv.prodComm Y X).trans e

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
@[simp] theorem axisBlock_other (f : X → Matrix Y Y ℝ) (a b : X) (x y : Y) :
    axisBlock (other e) f (e (a,x)) (e (b,y)) = if a = b then f a x y else 0 :=
  axisBlock_entry (other e) f x y a b

theorem factorized (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (a b : X) (x y : Y) :
    exp (axisBlock e (fun _ => A) + axisBlock (other e) (fun _ => B))
      (e (a,x)) (e (b,y)) = exp A a b * exp B x y := by
  have hh : Commute (axisBlock e (fun _ => A)) (axisBlock (other e) (fun _ => B)) := by
    change _ * _ = _ * _
    ext u v
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective u
    obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective v
    rw [Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp,← e.sum_comp,Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp [mul_ite,mul_comm]
  have ho (a b : X) (x y : Y) : exp (axisBlock (other e) (fun _ => B))
      (e (a,x)) (e (b,y)) = if a=b then exp B x y else 0 :=
    axisBlock_heat (other e) _ x y a b
  rw [Matrix.exp_add_of_commute _ _ hh,Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
  simp [axisBlock_heat,ho,ite_mul,mul_ite]

end Kernel
end Sweep
