module

public import Sweep.ChainRenew

/-! # Coercivity on the complement of the constant mode -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def Tilt (K : Matrix X X ℝ) (d : ℝ) (v u : X → ℝ) :=
  ∀ x, u x = v x + d * (K *ᵥ u) x

theorem Tilt.mean (h : Tilt K d v u) (hk : Markov K) :
    (1-d) * ∑ x, u x = ∑ x, v x := by
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,← mul_sum,hk.invariant] at ht
  linarith only [ht]

theorem Tilt.sum (h : Tilt K d v u) (hk : Markov K) :
    (1-d) * square u + d/2 * energy K u = ∑ x, u x * v x := by
  have he (x) : u x ^ 2 = u x * v x + d * (u x * (K *ᵥ u) x) := by
    linarith only [congrArg (u x * ·) (h x)]
  have ht := sum_congr (s₁ := univ) rfl (fun x _ => he x)
  rw [sum_add_distrib,← mul_sum] at ht
  rw [hk.energy_eq,square]
  linarith only [ht]

theorem Tilt.coercive (h : Tilt K d v u) (hk : Markov K) (hd : 1/2 ≤ d) (he : d ≤ 1) :
    energy K u ≤ 4 * ∑ x, u x * v x := by
  linarith only [h.sum hk,mul_nonneg (sub_nonneg.mpr he) (square_pos u),
    mul_le_mul_of_nonneg_right hd (hk.energy_pos u)]

theorem Tilt.bound (h : Tilt K d v u) (hk : Markov K) (hd : 1/2 ≤ d) (he : d < 1)
    (hg : Gap K a) (ha : 0 ≤ a) (hv : ∑ x, v x = 0) :
    energy K u ≤ 16 * a * square v := by
  have hu := (mul_eq_zero.mp ((h.mean hk).trans hv)).resolve_left (sub_pos.mpr he).ne'
  have ht := pow_le_pow_left₀ (hk.energy_pos u) (h.coercive hk hd he.le) 2
  have hc : (∑ x, u x * v x)^2 ≤ square u * square v :=
    sum_mul_sq_le_sq_mul_sq univ u v
  rcases (hk.energy_pos u).eq_or_lt with hz|hz
  · rw [← hz]; exact mul_nonneg (mul_nonneg (by norm_num) ha) (square_pos _)
  rw [← mul_le_mul_iff_right₀ hz]
  linarith only [ht,hc,mul_le_mul_of_nonneg_right (hg u hu) (square_pos v)]

end Sweep.Chain
