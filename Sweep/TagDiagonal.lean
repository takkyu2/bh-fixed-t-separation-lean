module

public import Sweep.TagBias

/-! # Uniform diagonal error from confining every leg to a fixed ball -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

variable {U V H : LabelKernel (Site L) (k+1)}

theorem Transfer.seam (ht : Transfer (bias x) (extent x) (Real.exp d) U V H)
    (a : Config (Site L) (k+1)) (ha : a 0 = x) :
    let b := turn _ _ a
    U a b ≤ H a b ∧ U a b - V a b ≤ Real.exp (-(d:ℝ)) * H a b := by
  let b := turn _ _ a
  have he : bias x b = bias x a * extent x a := bias_turn x a ha
  have hu : 0 ≤ U a b := (ht.lower _ _).trans (ht.upper _ _)
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < bias x a from Real.exp_pos _)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) (ht.free _ _)
    rw [he]
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp_iff.mpr (sum_nonneg fun _ _ => by positivity))
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀' (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ (show 0 < bias x b from Real.exp_pos _)
  have hp := ht.paid a b
  rw [← he] at hp
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_)
    (show 0 ≤ bias x b from (Real.exp_pos _).le)) hp
  exact mul_nonneg (Real.exp_pos _).le (ht.lower _ _)

theorem Transfer.diagonal (ht : Transfer (bias x) (extent x) (Real.exp d) U V H) :
    0 ≤ diagonalAt x V ∧ diagonalAt x V ≤ diagonalAt x U ∧
    diagonalAt x U ≤ diagonalAt x H ∧
    diagonalAt x U - diagonalAt x V ≤ Real.exp (-(d:ℝ)) * diagonalAt x H := by
  simp only [diagonalAt,← sum_sub_distrib,mul_sum]
  refine ⟨sum_nonneg fun a _ => ?_,sum_le_sum fun a _ => ?_,sum_le_sum fun a _ => ?_,
    sum_le_sum fun a _ => ?_⟩
  · split
    · exact ht.lower _ _
    exact le_rfl
  · split
    · exact ht.upper _ _
    exact le_rfl
  · split
    next ha => exact (ht.seam a ha).1
    exact le_rfl
  split
  next ha => exact (ht.seam a ha).2
  simp

theorem film_paid (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) (d k : ℕ) (u : Back (Site L) n m) :
    Transfer (bias x) (extent x) (Real.exp d)
      (run (run (tag k (cubicRates L r) t)) u)
      (run (run (narrow k x d r t)) u)
      (((parallelStep k (cubicRates L (Real.exp k * r)) t)^(n+1))^(m+1)) :=
  run_paid (Real.exp_pos _).le (run_paid (Real.exp_pos _).le (step_paid hr ht x d k)) u

end Mott.Tags

