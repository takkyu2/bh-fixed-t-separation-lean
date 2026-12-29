module

public import Sweep.SpaceOsc

/-! # A local square function controlling oscillations for every coupling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

def testSize (f : Site L → ℝ) := (1/(L:ℝ))^2 * square f + grid f

omit [NeZero L] in
theorem test_nonneg (f : Site L → ℝ) : 0 ≤ testSize f :=
  add_nonneg (mul_nonneg (sq_nonneg _) (square_pos _)) (grid_pos _)

omit [NeZero L] in
theorem test_grid (f : Site L → ℝ) : grid f ≤ testSize f :=
  le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (square_pos _))

theorem test_square (f : Site L → ℝ) : square f ≤ (L:ℝ)^2 * testSize f := by
  rw [testSize,mul_add,← mul_assoc,← mul_pow,mul_one_div,div_self (side_pos L).ne',
    one_pow,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (grid_pos _))

def charge (R : ℕ) (f : Site L → ℝ) (a : Site L) :=
  if R ≤ L then 2 * osc (4*R) f a / (R:ℝ)^3 else 2 * f a^2

omit [NeZero L] in
theorem charge_pos (R : ℕ) (f : Site L → ℝ) (a : Site L) : 0 ≤ charge R f a := by
  unfold charge
  have := osc_nonneg (4*R) f a
  split <;> positivity

theorem local_diff (f : Site L → ℝ) (hr : 0 < R) (hd : separation a b ≤ R) :
    (f a - f b)^2 ≤ charge R f a + charge R f b := by
  by_cases hl : R ≤ L
  · simp only [charge,ite_eq_left hl,← add_div]
    rw [le_div_iff₀ (by positivity),mul_comm]
    have ht := osc_pair f hd (3*R)
    rw [show 3*R+R = 4*R by omega] at ht
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast near_lower a hl) (sq_nonneg _)).trans ht
  simp only [charge,ite_eq_right hl]
  linarith only [sq_nonneg (f a+f b)]

theorem charge_sum (hr : 0 < R) (f : Site L → ℝ) :
    ∑ a, charge R f a ≤ 256000 * (R:ℝ)^2 * testSize f := by
  have ht := test_nonneg f
  by_cases hl : R ≤ L
  · simp only [charge,ite_eq_left hl,← sum_div,← mul_sum]
    rw [div_le_iff₀ (by positivity)]
    have hh := osc_sum (R := 4*R) (by omega) f
    push_cast at hh
    exact (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (test_grid f) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  simp only [charge,ite_eq_right hl,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (test_square f) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_of_not_ge hl)) _)
    (sq_nonneg _) (by norm_num)) ht

end Sweep.Chain
