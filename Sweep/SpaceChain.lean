module

public import Sweep.SpaceLevels

/-! # Lifting the trace inequality to a chain compared to a lattice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {R D : ℕ} {Y : Type} [Fintype Y] {p : Y → X} {a : Site L}

theorem Compare.line (h : Compare K s b Q) (hk : Markov K)
    (ha : Thin a (s ∘ p)) (hd : L ≤ 2^D) (u : X → ℝ) :
    ∑ i, u (p i)^2 ≤ 120000002 * ((D:ℝ)+2)^2 * Q * screen K L u := by
  have hi : Function.Injective p := Function.Injective.of_comp ha.injective
  have hp := hk.screen_pos L u
  have he : energy K u ≤ screen K L u :=
    le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (square_pos _))
  have hx : ∑ i, (u (p i)-u (b (s (p i))))^2 ≤ Q * screen K L u := by
    rw [← sum_image (f := fun x => (u x-u (b (s x)))^2) hi.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
      ((h.2.2.2.1 u).trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Q)))
  have hl : testSize (u ∘ b) ≤ Q * screen K L u := by
    have hh := h.screen_lift u
    simp only [sobolev,grid_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
    exact hh
  have ht := ha.trace hd (u ∘ b)
  simp only [Function.comp_apply] at ht
  have hn : (1:ℝ) ≤ ((D:ℝ)+2)^2 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) D])
  have hh : ∑ i, u (p i)^2 ≤ 2 * ∑ i, (u (p i)-u (b (s (p i))))^2 +
      2 * ∑ i, u (b (s (p i)))^2 := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (u (p i)-2*u (b (s (p i))))]
  linarith only [hh,hx,ht,mul_le_mul_of_nonneg_left hl (sq_nonneg ((D:ℝ)+2)),
    mul_le_mul_of_nonneg_right hn (mul_nonneg (Nat.cast_nonneg Q) hp)]

end Sweep.Chain
