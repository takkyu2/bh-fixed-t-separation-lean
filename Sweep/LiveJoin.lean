module

public import Sweep.LiveJoint
public import Sweep.SoftPacket
public import Sweep.SprayDraw

/-! # From arbitrary pin density back to the total self winding -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

theorem join_packets (f : Perm α) (P : Finset α) (q : α → ℝ) :
    self q f ≤ (#P+1:ℝ) * (arcPower f P q + 2 * removedPower f P q) := by
  let d := arc f P q
  have he (x y : α) : d x * (d y * flag (y ∈ loop f x)) ≤
      d x ^ 2/2 + d y ^ 2/2 := by
    by_cases h : y ∈ loop f x
    · rw [flag_one h,mul_one]; linarith only [sq_nonneg (d x-d y)]
    rw [flag_zero h,mul_zero,mul_zero]
    positivity
  have hh := sum_le_sum (s := P) fun x _ => sum_le_sum (s := P) fun y _ => he x y
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_div,d] at hh
  have hr : 0 ≤ removedPower f P q := sum_nonneg fun _ _ => cost_nonneg _ _
  have ha : 0 ≤ arcPower f P q := sum_nonneg fun _ _ => sq_nonneg _
  rw [all_packets f P]
  unfold arcPower at *
  simp only [← mul_sum]
  linarith only [hh,hr,ha,mul_nonneg (Nat.cast_nonneg #P) hr]

theorem weighted_packets (f : Perm α) (P : Finset α) (q : α → ℝ) (a : ℝ) :
    2 * a * self q f ≤
      a^2 * (arcPower f P q + 2 * removedPower f P q) + (#P+1:ℝ)*self q f := by
  have hp : 0 ≤ self q f := sum_nonneg fun _ _ => cost_nonneg _ _
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < #P+1)]
  linarith only [mul_le_mul_of_nonneg_left (join_packets f P q) (sq_nonneg a),
    mul_nonneg (sq_nonneg (a-(#P+1:ℝ))) hp]

def overhead (S : Spray α) := (∑ i, S.p i) + 1

theorem overhead_pos : 0 < overhead S :=
  add_pos_of_nonneg_of_pos (sum_nonneg fun x _ => (S.bounds x).1) one_pos

theorem pin_discount (f : Perm α) (q : α → ℝ) :
    self q f ≤ overhead S * S.law.eval (fun a =>
      arcPower f (marks a) q + 2 * removedPower f (marks a) q) := by
  have hh := S.law.eval_mono fun a _ => weighted_packets f (marks a) q (overhead S)
  rw [Weighted.eval_const,total,mul_one,Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_right] at hh
  simp only [Weighted.eval_add,Spray.Fits.size_law,Weighted.eval_const,total,mul_one] at hh ⊢
  change _ ≤ _ + overhead S * self q f at hh
  rw [← mul_le_mul_iff_right₀ (overhead_pos S)]
  linarith only [hh]

end Mott.Wind.Resolvent
