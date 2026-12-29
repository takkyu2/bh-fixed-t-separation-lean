module

public import Sweep.ParcelTravel

/-! # Bilinear profile identity and its exact spatial average -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast

def dot (q : Tip (Site L) p) (A B : Weighted (Site L)) :=
  ∑ i, light q.1 A i * ∑ j, light q.1 B j * flag (orbit q.2 i = orbit q.2 j)

omit [NeZero L] in
theorem dot_swap (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    dot q A B = dot q B A := by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by rw [show (orbit q.2 j = orbit q.2 i) ↔ orbit q.2 i = orbit q.2 j from eq_comm,mul_left_comm]

omit [NeZero L] in
theorem cycleGap_eq (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    cycleGap q A B = power q A + power q B - 2*dot q A B := by
  rw [two_mul,dot_swap q A B]
  have ht : dot q B A = dot q A B := dot_swap q B A
  simp only [cycleGap,power,Spray.expand,sub_mul,sum_sub_distrib,mul_sub]
  unfold dot at *
  linarith only [ht]

omit [NeZero L] in
theorem dot_eval (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    dot q A B = B.eval (fun x => ∑ i, light q.1 A i *
      ∑ j ∈ seatsAt q.1 x, flag (orbit q.2 i = orbit q.2 j)) := by
  rw [dot,B.eval_sum univ (fun i x => light q.1 A i *
    ∑ j ∈ seatsAt q.1 x, flag (orbit q.2 i = orbit q.2 j))]
  exact sum_congr rfl fun i _ => by rw [Weighted.eval_mul,transfer]

theorem dot_mixture (q : Tip (Site L) p) (hs : 0 < s) (hc : 0 < c)
    (A : Weighted (Site L)) :
    (unif (Site c)).eval (fun i => dot q A (boxLaw L s (child c 0 i))) =
      dot q A (boxLaw L (s*c) 0) := by
  simp only [dot_eval]
  rw [boxLaw_mul L hs hc]

open Tip

omit [NeZero L] in
theorem dot_small (q : Tip (Site L) p) (A : Weighted (Site L)) (hB : sparse B η) :
    dot q A B ≤ ((p:ℝ)*η) * A.eval
      (fun x => ∑ i ∈ seatsAt q.1 x, lengthFrac q.2 i) := by
  rw [dot,← transfer,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (positive _ _ _)
  refine (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hB (place q.1 j)) (flag_nonneg _)).trans ?_
  have ht (j) : (orbit q.2 i = orbit q.2 j) ↔ q.2.SameCycle i j := Spray.group_eq q.2 i j
  simp_rw [ht]
  rw [← mul_sum,flag_count,lengthFrac]
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (by have := i.isLt; omega)
  change η * ((orbit q.2 i).card:ℝ) ≤ _
  field_simp
  exact le_rfl

end Mott.Profile
