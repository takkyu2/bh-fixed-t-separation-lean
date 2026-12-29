module

public import Sweep.ChainYoung

/-! # Controlling the signed displacement at one step by the dissipation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

theorem Markov.jump_force (hk : Markov K) (q u : X → ℝ) :
    (∑ x, q x * (K *ᵥ u) x) ≤ (∑ x, q x * u x) + 8 * square q + energy K u / 32 := by
  have ht (x y) : K x y * (q x * u y) ≤
      K x y * (q x * u x) + 8*(K x y * q x^2) + K x y * (u x-u y)^2 / 32 := by
    linarith only [mul_nonneg (hk.1 x y) (sq_nonneg (16*q x - (u y-u x)))]
  have he := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => ht x y
  simp only [sum_add_distrib,← sum_div,← mul_sum,mul_left_comm (K _ _) (q _),
    ← sum_mul,hk.2.1,one_mul] at he
  simp only [mulVec,dotProduct,square,energy]
  exact he

theorem Compare.force_bound (h : Compare K s b Q) (hk : Markov K) (q u : X → ℝ) :
    (∑ x, q x * u x) ≤ 8*allowance s q Q + loss K u Q L/32 :=
  young ((square_pos _).trans (h.allow q))
    (add_nonneg (hk.energy_pos u) (div_nonneg (square_pos u) h.window_pos.le))
    (h.force hk q u)

theorem Compare.step_bound (h : Compare K s b Q) (hk : Markov K) (q u : X → ℝ) :
    (∑ x, q x * (K *ᵥ u) x) ≤
      16*allowance s q Q + energy K u/16 + Chain.square u / window Q L /32 := by
  have hh := h.force_bound hk q u
  rw [loss] at hh
  linarith only [hk.jump_force q u,hh,h.allow q]

end Sweep.Chain
