module

public import Sweep.SprayPower

/-! # A quadratic bound for the signed count on one cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

omit [Fintype α] [DecidableEq α] in
theorem sign_unit (R B : Finset α) (i : α) : |signAt R B i| ≤ 1 := by
  have h₁ := flag_unit (i ∈ R)
  have h₂ := flag_unit (i ∈ B)
  unfold signAt
  exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩

omit [DecidableEq α] in
theorem colour_unit (f : Perm α) (P R B : Finset α) (i : α) :
    |colour f P R B i| ≤ flag (Live f P i) := by
  by_cases h : Live f P i
  · obtain ⟨x,hx⟩ := h.arc
    rw [flag_one h,read_arc hx]
    exact sign_unit R B x
  rw [flag_zero h,colour,sent_dead h,sent_dead h,sub_self,abs_zero]

variable (D : Spray α) (f : Perm α) (R B : Finset α) (A : Finset α)
  (x : α) (ha : ∀ i, i ∈ A ↔ f.SameCycle i x)

theorem abs_beam (i : α) : |D.beam f R B i| ≤ D.reach f i :=
  (D.law.abs_eval _).trans (D.law.eval_mono fun _ _ => colour_unit _ _ _ _ _)

include ha

theorem score_nonneg : 0 ≤ ∑ i ∈ A, D.score f R B i := by
  rcases (D.unit f x).1.eq_or_lt with he|he
  · refine le_of_eq (sum_eq_zero ?_).symm
    intro i hi
    have hz := D.abs_beam f R B i
    rw [D.reach_eq ((ha i).mp hi),← he,abs_nonpos_iff] at hz
    rw [score,hz,mul_zero]
  exact nonneg_of_mul_nonneg_right ((sum_nonneg fun i _ =>
    mul_nonneg (D.bounds i).1 (sq_nonneg _)).trans (D.power f R B A x ha)) (by positivity)

theorem one_cycle :
    (∑ i ∈ A, D.p i * signAt R B i)^2 ≤
      (∑ i ∈ A, D.p i) * (2 * ∑ i ∈ A, D.score f R B i) + ∑ i ∈ A, D.p i := by
  let X := ∑ i ∈ A, D.p i
  let T := ∑ i ∈ A, D.p i * signAt R B i
  let W := ∑ i ∈ A, D.score f R B i
  have hx : 0 ≤ X := sum_nonneg fun i _ => (D.bounds i).1
  have hw : 0 ≤ W := D.score_nonneg f R B A x ha
  have ht : |T| ≤ X := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (D.bounds i).1]
    exact mul_le_of_le_one_right (D.bounds i).1 (sign_unit _ _ _))
  have hj : D.reach f x * T^2 ≤ X * (2*W) := by
    rcases (D.unit f x).1.eq_or_lt with he|he
    · rw [← he,zero_mul]; positivity
    apply le_of_mul_le_mul_right _ he
    have hc : (∑ i ∈ A, D.p i * D.beam f R B (f.symm i))^2 ≤
        X * ∑ i ∈ A, D.p i * D.beam f R B (f.symm i)^2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (D.bounds i).1)
        (fun i _ => mul_nonneg (D.bounds i).1 (sq_nonneg _))
        (fun _ _ => le_of_eq (by ring))
    rw [D.balance f R B A x ha] at hc
    have hd := hc.trans (mul_le_mul_of_nonneg_left (D.power f R B A x ha) hx)
    change (T * D.reach f x)^2 ≤ X * (2 * D.reach f x * W) at hd
    linarith only [hd]
  have hm : X * (1-D.reach f x) ≤ 1 := D.miss f x A fun i hi => (ha i).mp hi
  have hr := mul_le_mul_of_nonneg_left (show T^2 ≤ X^2 by
      simpa using pow_le_pow_left₀ (abs_nonneg T) ht 2)
    (sub_nonneg.mpr (D.unit f x).2)
  change T^2 ≤ X * (2*W) + X
  linarith only [hj,hr,mul_le_mul_of_nonneg_left hm hx]

end Spray
end Mott
