module

public import Sweep.ChainVariance

/-! # A force estimate at the diffusion window -/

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

def allowance (s : X → Site L) (q : X → ℝ) (Q : ℕ) :=
  1536 * (Q:ℝ)^3 * budget s (fun x => q x)

def loss (K : Matrix X X ℝ) (u : X → ℝ) (Q L : ℕ) :=
  energy K u + square u / window Q L

theorem window_real (Q L : ℕ) : (window Q L:ℝ) = 768 * (Q:ℝ)^2 * (L:ℝ)^2 := by
  unfold window cutoff clock
  push_cast
  ring

theorem Compare.window_pos (h : Compare K s b Q) : 0 < (window Q L:ℝ) := by
  have hq : (0:ℝ) < Q := by exact_mod_cast h.1
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [window_real]
  positivity

theorem Compare.allow (h : Compare K s b Q) (q : X → ℝ) :
    Chain.square q ≤ allowance s q Q := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  refine le_trans (b := budget s (fun x => q x)) ?_
    (le_mul_of_one_le_left (budget_pos _ _)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)))
  unfold budget
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (norm_nonnegative _))
  simp only [Chain.square,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem Compare.force (h : Compare K s b Q) (hk : Markov K) (q u : X → ℝ) :
    (∑ x, q x * u x)^2 ≤ allowance s q Q * loss K u Q L := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have ht : screen K L u ≤ 768 * (Q:ℝ)^2 * loss K u Q L := by
    rw [screen,loss,mul_add,window_real]
    have he : 768 * (Q:ℝ)^2 * (Chain.square u / (768 * (Q:ℝ)^2 * (L:ℝ)^2)) =
        (1/(L:ℝ))^2 * Chain.square u := by field_simp
    rw [he,add_comm]
    exact add_le_add (le_mul_of_one_le_left (hk.energy_pos u)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq))) le_rfl
  have hp := budget_pos s (fun x => (q x:ℂ))
  refine (h.screened_real q u).trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
  unfold allowance
  ring

theorem young {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : t^2 ≤ a*b) :
    t ≤ 8*a + b/32 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_mul] at ht
    linarith only [sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)),h,hb]
  rw [← mul_le_mul_iff_right₀ h]
  linarith only [ht,sq_nonneg (t - 16*a)]

end Sweep.Chain
