module

public import Sweep.GateRisk

/-! # Separating the cost of missed cycles before taking a second moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Spray

variable (S : Spray α)

variable {r η : ℝ} {n k : ℕ}

theorem held_power (f : Perm α) (P : Finset α) (q : α → ℝ) :
    self q f - removedPower f P q ≤ (#P+1:ℝ) * arcPower f P q := by
  let d := arc f P q
  have he (x y : α) : d x * (d y * flag (y ∈ loop f x)) ≤
      d x ^ 2/2 + d y ^ 2/2 := by
    by_cases h : y ∈ loop f x
    · rw [flag_one h,mul_one]; linarith only [sq_nonneg (d x-d y)]
    rw [flag_zero h,mul_zero,mul_zero]
    positivity
  have hh := sum_le_sum (s := P) fun x _ => sum_le_sum (s := P) fun y _ => he x y
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_div,d] at hh
  have ha : 0 ≤ arcPower f P q := sum_nonneg fun _ _ => sq_nonneg _
  rw [all_packets f P]
  unfold arcPower at *
  simp only [← mul_sum]
  linarith only [hh,ha]

theorem packets_separate (f : Perm α) (P : Finset α) (q : α → ℝ) (a : ℝ) :
    2*a*(self q f - removedPower f P q) ≤
      a^2 * arcPower f P q + (#P+1:ℝ)*self q f := by
  have hs : 0 ≤ self q f := sum_nonneg fun _ _ => cost_nonneg _ _
  have hr : 0 ≤ removedPower f P q := sum_nonneg fun _ _ => cost_nonneg _ _
  have hi : 0 ≤ self q f - removedPower f P q :=
    sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => cost_nonneg _ _))
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < #P+1)]
  linarith only [mul_le_mul_of_nonneg_left (held_power f P q) (sq_nonneg a),
    mul_nonneg (sq_nonneg (a-(#P+1:ℝ))) hi,mul_nonneg (sq_nonneg (#P+1:ℝ)) hr]

def meanPacket (f : Perm α) (q : α → ℝ) := S.law.eval fun a => arcPower f (marks a) q

theorem mean_gap (f : Perm α) (q : α → ℝ) :
    self q f ≤ overhead S * meanPacket S f q + 2 * S.law.eval (fun a =>
      removedPower f (marks a) q) := by
  have hh := S.law.eval_mono fun a _ => packets_separate f (marks a) q (overhead S)
  rw [Weighted.eval_mul,Weighted.eval_sub,Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_right] at hh
  simp only [Weighted.eval_add,Spray.Fits.size_law,Weighted.eval_const,total,mul_one] at hh
  change _ ≤ _ + overhead S * self q f at hh
  rw [← mul_le_mul_iff_right₀ (overhead_pos S)]
  unfold meanPacket
  linarith only [hh]

end Mott.Wind.Resolvent
