module

public import Sweep.ChainKernel

/-! # Dissipation of the half-lazy kernel without detailed balance -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

theorem Markov.energy_eq (h : Markov K) (u : X → ℝ) :
    energy K u = 2 * (square u - ∑ x, u x * (K *ᵥ u) x) := by
  have hx := h.row_eval (fun x => u x ^ 2)
  have hy := h.invariant (fun x => u x ^ 2)
  have he (x y : X) : K x y * (u x - u y)^2 =
      K x y * u x ^ 2 - 2 * (u x * (K x y * u y)) + K x y * u y ^ 2 := by ring
  simp only [energy,he,sum_add_distrib,sum_sub_distrib,hx,← mul_sum]
  change _ + (∑ x, (K *ᵥ fun y => u y ^ 2) x) = _
  rw [hy]
  simp only [square,mulVec,dotProduct]
  ring

variable [DecidableEq X]

def slow (K : Matrix X X ℝ) := (1/2:ℝ) • (1 + K)

omit [Fintype X] in
theorem slow_flip (K : Matrix X X ℝ) : (slow K)ᵀ = slow Kᵀ := by
  rw [slow,transpose_smul,transpose_add,transpose_one,slow]

theorem Markov.slow_markov (h : Markov K) : Markov (slow K) := by
  simp only [Markov,slow,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,
    ← mul_sum,sum_add_distrib,h.2.1,h.2.2]
  refine ⟨fun x y => mul_nonneg (by norm_num) (add_nonneg (by split <;> norm_num) (h.1 _ _)),?_⟩
  norm_num

theorem slow_apply (K : Matrix X X ℝ) (u : X → ℝ) (x : X) :
    (slow K *ᵥ u) x = (u x + (K *ᵥ u) x)/2 := by
  rw [slow,smul_mulVec,add_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

theorem Markov.dissipate (h : Markov K) (u : X → ℝ) :
    square (slow K *ᵥ u) + energy K u / 4 ≤ square u := by
  have hh : 4 * square (slow K *ᵥ u) =
      square u + 2 * (∑ x, u x * (K *ᵥ u) x) + square (K *ᵥ u) := by
    simp only [square,mul_sum,← sum_add_distrib,slow_apply]
    exact sum_congr rfl fun x _ => by ring
  rw [h.energy_eq]
  linarith only [h.square_step u,hh]

omit [DecidableEq X] in
theorem Markov.mul (ha : Markov K) (hb : Markov A) : Markov (K * A) := by
  refine ⟨fun x y => sum_nonneg fun z _ => mul_nonneg (ha.1 _ _) (hb.1 _ _),?_,?_⟩
  · intro x
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,hb.2.1,mul_one,ha.2.1]
  intro y
  exact ha.invariant (fun z => A z y) |>.trans (hb.2.2 y)

theorem Markov.pow (h : Markov K) (n : ℕ) : Markov (K^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,Markov,Matrix.one_apply]
    exact ⟨fun x y => by split <;> norm_num,by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Sweep.Chain
