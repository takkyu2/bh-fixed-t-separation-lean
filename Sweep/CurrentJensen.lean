module

public import Sweep.CurrentField

/-! # From local exponential occupation estimates to a quadratic current bound -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


theorem subprob_exp {E : Type} [Fintype E] (w f : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (ht : ∑ e, w e ≤ 1) :
    Real.exp (∑ e, w e * f e) ≤ 1 + ∑ e, w e * Real.exp (f e) := by
  let p : Option E → ℝ := fun a => a.elim (1-∑ e, w e) w
  let g : Option E → ℝ := fun a => a.elim 0 f
  have hp : ∀ e ∈ univ, 0 ≤ p e := by
    rintro (_|e) _
    · exact sub_nonneg.mpr ht
    exact hw _
  have hs : ∑ a, p a = 1 := by simp [p,Fintype.sum_option]
  have h := convexOn_exp.map_sum_le (p := g) hp hs (by simp)
  simp only [p,g,Fintype.sum_option,Option.elim_none,Option.elim_some,smul_eq_mul,mul_zero,
    zero_add,Real.exp_zero,mul_one] at h
  exact h.trans (add_le_add_left (sub_le_self _ (sum_nonneg fun e _ => hw e)) _)

theorem fee_le {a : ℝ} (ha : |a| ≤ 1) : fee a ≤ a^2 := by
  have hn : |-a| ≤ 1 := by rwa [abs_neg]
  unfold fee
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ha)).2,
    (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hn)).2]

theorem projected_pos (hv : 0 ≤ v) (g : ℝ) (x y : Config L) : 0 ≤ projected H₀ v g x y := by
  rw [projected_eq]
  exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun r _ =>
    heat_pos (cloud_off _ (fun _ => hv)) _ _)

theorem tilted_charge [NeZero L] (hv : 0 ≤ v) (g : ℝ) {z : Edge L → ℝ}
    (h : Oriented (draw z)) :
    trace (joiner H₀ * exp (tilted v g (draw z))) ≤
      ∑ x, projected H₀ v g x x * Real.exp (price v z x) := by
  have hc := price_comm H₀ v z
  rw [← row_price v g h] at hc
  have ht := trace_test (seal_symm H₀) (by positivity : (0:ℝ) < Fintype.card H₀)
    (twice H₀) (walk_symm L v g) (walk_commute H₀ v g) (tilted_comm H₀ v g z)
    (increment_pos hv g h) hc
  rwa [row_price v g h] at ht

end Sweep.Current
