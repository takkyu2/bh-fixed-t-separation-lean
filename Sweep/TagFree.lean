module

public import Sweep.TransferRun
public import Mott.Series
public import Mott.Dial

/-! # Closing a rooted free cycle costs one return probability, independently of volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def slots (k : ℕ) (M : Matrix S S ℝ) : LabelKernel S k :=
  Matrix.of fun a b => ∏ i, M (a i) (b i)

omit [DecidableEq S] in
theorem slots_mul (k : ℕ) (M R : Matrix S S ℝ) :
    slots k (M*R) = slots k M * slots k R := by
  ext a b
  simp only [slots,of_apply,Matrix.mul_apply]
  simp only [← prod_mul_distrib]
  exact Fintype.prod_sum fun i y => M (a i) y * R y (b i)

theorem slots_pow (k : ℕ) (M : Matrix S S ℝ) (n : ℕ) :
    slots k (M^(n+1)) = (slots k M)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ (slots _ _),slots_mul,ih]

def diagonalAt (x : S) (W : LabelKernel S (k+1)) :=
  ∑ a : Config S (k+1), if a 0 = x then W a (turn S (k+1) a) else 0

theorem cut_split (W : LabelKernel S (k+1)) :
    cut W (turn S (k+1)) = ∑ x, diagonalAt x W := by
  unfold diagonalAt
  rw [sum_comm]
  simp [cut]

theorem slots_close (x : S) (M : Matrix S S ℝ) (k : ℕ) :
    diagonalAt x (slots (k+1) M) = (M^(k+1)) x x := by
  rw [diagonalAt,← (Fin.consEquiv (fun _ : Fin (k+1) => S)).sum_comp,Fintype.sum_prod_type,
    sum_eq_single_of_mem x (mem_univ _)]
  · rw [pow_succ,← Steps.sum_suffix]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply,Fin.cons_zero,ite_true,slots,of_apply,turn_at,
      Fin.prod_univ_castSucc,rotate_mid,Fin.cons_succ,finRotate_last]
    rfl
  intro y _ hy
  simp [hy]

end Mott.Tags

