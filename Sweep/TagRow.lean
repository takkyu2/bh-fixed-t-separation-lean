module

public import Sweep.TagFree
public import Mott.Rates
public import Mott.Fugacity

/-! # Uniform control by the return of a free walk at enlarged rate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

theorem rates_nn (hr : 0 ≤ r) (x y : Site L) : 0 ≤ cubicRates L r x y :=
  traffic_nonneg (fun _ => hr) x y

def walk (L : ℕ) (r t : ℝ) := Matrix.of (leg (cubicRates L r) t)

theorem walk_row (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) :
    ∑ y, walk L r t x y ≤ Real.exp (t*(6*r)) := by
  simp only [walk,of_apply,leg,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true]
  have hu := mul_le_mul_of_nonneg_left (cubicRates_sum hr x) ht
  linarith [Real.add_one_le_exp (t*(6*r))]

theorem walk_pow (hr : 0 ≤ r) (ht : 0 ≤ t) (N : ℕ) (x : Site L) :
    ∑ y, (walk L r t ^ N) x y ≤ Real.exp (t*(6*r)) ^ N := by
  induction N generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ N ih =>
    rw [pow_succ',pow_succ' (Real.exp _)]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y)
       (show 0 ≤ walk L r t x y from leg_nonneg (rates_nn hr) ht x y)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (walk_row hr ht x) (by positivity)

def allowance (k : ℕ) (r β : ℝ) := Real.exp (β * 6 * (Real.exp k * r) * k)

theorem allowance_pos (k : ℕ) (r β : ℝ) : 0 < allowance k r β := Real.exp_pos _

theorem free_cost (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) (k n m : ℕ) :
    diagonalAt x (((parallelStep (k+1) (cubicRates L (Real.exp (k+1:ℕ) * r)) t)^(n+1))^(m+1)) ≤
      allowance (k+1) r (elapsed n m t) := by
  let q := Real.exp (k+1:ℕ) * r
  have hq : 0 ≤ q := by unfold q; positivity
  let N := (n+1)*((m+1)*(k+1))
  change diagonalAt x (((slots (k+1) (walk L q t))^(n+1))^(m+1)) ≤ _
  rw [← slots_pow,← slots_pow,slots_close,← pow_mul,← pow_mul]
  have hh : ∀ y z, 0 ≤ walk L q t y z := leg_nonneg (rates_nn hq) ht
  refine (single_le_sum (s := univ) (f := fun y => (walk L q t ^ N) x y)
    (fun y _ => entries_pow_nonneg hh N x y) (mem_univ x)).trans ((walk_pow hq ht N x).trans ?_)
  rw [← Real.exp_nat_mul,allowance,elapsed]
  apply le_of_eq
  congr 1
  unfold N q
  push_cast
  ring

end Mott.Tags

