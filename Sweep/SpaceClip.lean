module

public import Sweep.ChainScreen

/-! # Testing a directed Poisson inequality against its truncated potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {w : ℝ}

def clip (u : X → ℝ) (a : ℝ) := fun x => min (u x) a

omit [DecidableEq X] [Fintype X] in
theorem clip_limit (u : X → ℝ) (a : ℝ) (x : X) : clip u a x ≤ a := min_le_right _ _

omit [DecidableEq X] [Fintype X] in
theorem clip_under (u : X → ℝ) (a : ℝ) (x : X) : clip u a x ≤ u x := min_le_left _ _

omit [DecidableEq X] in
theorem Markov.clip_energy (h : Markov K) (u : X → ℝ) (a : ℝ) :
    energy K (clip u a) ≤ 2 * ∑ x, clip u a x * (u x - (K *ᵥ u) x) := by
  let v := clip u a
  have hd (x : X) : 0 ≤ (K *ᵥ (u-v)) x :=
    sum_nonneg fun y _ => mul_nonneg (h.1 _ _) (sub_nonneg.mpr (clip_under u a y))
  have ht := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_right (clip_limit u a x) (hd x)
  have he (x : X) : a * (u x - v x) = v x * (u x - v x) := by
    unfold v clip
    rcases le_total (u x) a with ht|ht
    · rw [min_eq_left ht,sub_self,mul_zero,mul_zero]
    rw [min_eq_right ht]
  rw [← mul_sum,h.invariant] at ht
  rw [mul_sum] at ht
  simp only [mulVec_sub,Pi.sub_apply,he] at ht
  rw [h.energy_eq]
  change 2 * (square v - ∑ x, v x * (K *ᵥ v) x) ≤ 2 * ∑ x, v x * (u x - (K *ᵥ u) x)
  change (∑ x, v x * ((K *ᵥ u) x - (K *ᵥ v) x)) ≤ ∑ x, v x * (u x-v x) at ht
  simp only [square,sq,mul_sub,sum_sub_distrib] at ht ⊢
  linarith only [ht]

end Sweep.Chain
