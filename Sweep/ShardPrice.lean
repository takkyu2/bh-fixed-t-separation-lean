module

public import Sweep.ShardCap

/-! # Cost of one random thinning, uniform in the initial partition -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


namespace TestSet
variable (G : TestSet α) {J : ℝ}


open Spray
variable (S : Spray α) {r : ℝ}

def thinError (α : Type) [Fintype α] (k : ℕ) :=
  (2*48019^2*(Fintype.card α:ℝ)^5) * ((Fintype.card α:ℝ)^2 * Real.exp (-(k:ℝ)/4))

theorem thinError_pos (k : ℕ) : 0 ≤ thinError α k := by unfold thinError; positivity

theorem markLoss_ge (hJ : 1 ≤ J) (k : ℕ) : 2 ≤ markLoss J k := by
  have : 0 ≤ J := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem thin (hg : G.cap) (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hJ : 1 ≤ J) (f : Perm α) (U : Finset α) (k : ℕ) :
    draw S U (G.diagonal f) ≤ (1+1/J)*G.diagonal f U +
      markLoss J k*G.crossTotal f U + thinError α k := by
  let A := (1+1/J)*G.diagonal f U + markLoss J k*G.crossTotal f U
  let N := 2*48019^2*(Fintype.card α:ℝ)^5
  have ht : 0 ≤ J := by linarith
  have ha : 0 ≤ A := add_nonneg (mul_nonneg (by positivity) (G.diagonal_pos _ _))
    (mul_nonneg ((show (0:ℝ) ≤ 2 by norm_num).trans (markLoss_ge hJ k)) (G.crossTotal_pos _ _))
  have hn : 0 ≤ N := by unfold N; positivity
  have he (y : Toss α) : G.diagonal f (U ∩ marks y) ≤ A + N * flag (¬joins f U k y) := by
    by_cases h : joins f U k y
    · rw [flag_zero (not_not.mpr h),mul_zero,add_zero]
      exact G.combine hJ inter_subset_left h
    rw [flag_one h,mul_one]
    exact (G.rough hg f _).trans (le_add_of_nonneg_left ha)
  refine (S.law.eval_mono fun y _ => he y).trans ?_
  rw [Weighted.eval_add,Weighted.eval_const,total,mul_one,Weighted.eval_mul,← Weighted.event_flag]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (oversized S hr hp hu f U k) hn)

theorem thin_top (hg : G.cap) (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hJ : 1 ≤ J) (f : Perm α) (k : ℕ) :
    draw S univ (G.diagonal f) ≤
      markLoss J k*(Fintype.card α * (48019:ℝ))^2 + thinError α k := by
  have hv := markLoss_ge hJ k
  have hh : 1/J ≤ 1 := (div_le_iff₀ (by linarith : 0 < J)).mpr (by simpa)
  refine (G.thin S hg hr hp hu hJ f univ k).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.full_arcs hg f) (by linarith))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (G.diagonal_pos _ _)) le_rfl

end TestSet

end Mott.Wind.Resolvent
