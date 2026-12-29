module

public import Sweep.CurrentStock
public import Sweep.CurrentJensen

/-! # The exact time-cut marginal at full Bose symmetry -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def diagonalLaw (v g : ℝ) (x : Config L) :=
  factor L v g * projected (⊤ : Subgroup (Perm L)) v g x x

theorem all_seams (f : Perm L → ℝ) :
    ∑ r : (⊤ : Subgroup (Perm L)), f r.val = ∑ r, f r := by
  let t : (⊤ : Subgroup (Perm L)) ≃* Perm L := Subgroup.topEquiv
  exact t.sum_comp f

theorem diagonal_sum (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    ∑ x : Config L, diagonalLaw v g x = 1 := by
  rw [← law_total L hv hg,← all_seams,← bill_total _ hv hg]
  simp only [diagonalLaw,trace,diag_apply,mul_sum]

theorem diagonal_nonneg (hv : 0 ≤ v) (hg : 0 ≤ g) (x : Config L) : 0 ≤ diagonalLaw v g x :=
  mul_nonneg (factor_pos L hv hg).le (projected_pos _ hv g _ _)

theorem diagonal_eq (v : ℝ) (hg : 0 < g) (x : Config L) :
    diagonalLaw v g x = (∑ σ : Perm L, Mott.labelledThermal L g⁻¹ (v*g) x (x ∘ σ)) /
      ((L^3).factorial * Mott.Z L g⁻¹ (v*g)) := by
  rw [diagonalLaw,projected_eq,factor,div_mul_eq_mul_div,← mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul,Z_eq L v hg,pooled,bulk,cloud_eq,scaled_H L v hg]
  exact congrArg (· / _) (all_seams (fun σ => Mott.labelledThermal L g⁻¹ (v*g) x (x ∘ σ)))

theorem diagonal_growth (v : ℝ) (hg : 0 < g) (a : Site L) :
    ∑ x : Config L, diagonalLaw v g x * Real.exp (population x a) =
      Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a := by
  have hp (x : Config L) : population x a = (Mott.number (Mott.occupation x) a : ℝ) := by
    simp [population,Mott.number_eq_sum]
  rw [Mott.Tags.growth,Mott.symTrace,Mott.partition_trace,Mott.Profile.traceOf,div_div]
  simp only [Mott.Tags.probe,diagonal_eq v hg,hp,div_mul_eq_mul_div,sum_mul,sum_div]

end Sweep.Current
