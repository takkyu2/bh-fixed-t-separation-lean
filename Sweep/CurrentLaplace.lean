module

public import Sweep.CurrentCut

/-! # Exponential bounds for the physical current on a fixed-radius Euclidean ball -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


variable {C : ℝ} {z : Edge L → ℝ}

theorem budget (hv : 1 ≤ v) (ht : v * ∑ e, z e ^ 2 ≤ 1) :
    ∑ e, v * fee (z e) ≤ v * ∑ e, z e ^ 2 := by
  have hu := (le_mul_of_one_le_left (sum_nonneg fun e _ => sq_nonneg (z e)) hv).trans ht
  rw [mul_sum]
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (fee_le ?_) (zero_le_one.trans hv)
  have h := (single_le_sum (fun e _ => sq_nonneg (z e)) (mem_univ e)).trans hu
  rw [abs_le]
  constructor <;> nlinarith

theorem saved (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (ht : v * ∑ e, z e ^ 2 ≤ 1) :
    ∑ x, diagonalLaw v g x * Real.exp (price v z x) ≤
      Real.exp (C * (v * ∑ e, z e ^ 2)) := by
  have hv' := zero_le_one.trans hv
  have hw (e : Edge L) := mul_nonneg hv' (fee_pos (z e))
  have hh := budget hv ht
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (subprob_exp _ (fun e => population x (src e)) hw (hh.trans ht))
      (diagonal_nonneg hv' hg.le x)).trans ?_
  conv_lhs => simp only [mul_add,mul_one,sum_add_distrib,diagonal_sum L hv' hg.le,mul_sum]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm, sum_comm]
  refine add_le_add_left ?_ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hc)
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have he := h (src e)
  rw [← diagonal_growth v hg] at he
  rw [mul_comm C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (hw e))
  rw [mul_sum]
  exact sum_le_sum fun x _ => (mul_left_comm _ _ _).le

theorem laplace [NeZero L] (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (ht : v * ∑ e, z e ^ 2 ≤ 1) (ho : Oriented (draw z)) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
      mass v g a * Real.exp (line (draw z) a.2.2)) m ∧
        m ≤ Real.exp (C * (v * ∑ e, z e ^ 2)) := by
  have hv' := zero_le_one.trans hv
  have hs := tilted_sum (⊤ : Subgroup (Perm L)) v g (draw z)
  refine ⟨_,?_,(mul_le_mul_of_nonneg_left (tilted_charge ⊤ hv' g ho)
    (factor_pos L hv' hg.le).le).trans ?_⟩
  · apply hs.congr_fun
    intro n
    simp only [History,Fintype.sum_prod_type]
    exact (all_seams (fun r => ∑ x : Config L, ∑ w : Word L n,
      mass v g (r,x,w) * Real.exp (line (draw z) w))).symm
  conv_lhs => simp only [mul_sum,← mul_assoc]
  exact saved hv hg hc h ht

end Sweep.Current
