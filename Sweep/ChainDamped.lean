module

public import Sweep.ChainOneStep

/-! # A finite-horizon energy inequality for additive displacements -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

variable [DecidableEq X]

def level (Q L n : ℕ) : ℝ := 2 - n / (window Q L:ℝ)

omit [DecidableEq X] in
theorem Compare.level_mem (h : Compare K s b Q) (hn : n ≤ window Q L) :
    1 ≤ level Q L n ∧ level Q L n ≤ 2 := by
  rw [level]
  have ht := (div_le_one h.window_pos).mpr (Nat.cast_le.mpr hn)
  constructor <;> linarith only [ht,div_nonneg (Nat.cast_nonneg n) h.window_pos.le]

theorem Compare.carry_bound (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ) (n : ℕ) :
    Chain.square (carry K q (n+1)) ≤ Chain.square (carry K q n) +
      (13*allowance s q Q + Chain.square (carry K q n) / window Q L /32) -
      energy K (carry K q n) / 8 := by
  have hh := h.force_bound hk q (carry K q n)
  rw [loss] at hh
  rw [carry_square hk]
  linarith only [hh,h.step_bound hk q (carry K q n),hk.dissipate (carry K q n),h.allow q,
    square_pos q,hk.energy_pos (carry K q n)]

theorem Compare.work_step (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ)
    (hn : n+1 ≤ window Q L) :
    cost K q (n+1) + level Q L (n+1) * Chain.square (carry K q (n+1)) ≤
      cost K q n + level Q L n * Chain.square (carry K q n) + 43*allowance s q Q := by
  let u := carry K q n
  obtain ⟨h₁,h₂⟩ := h.level_mem hn
  have ha := (square_pos _).trans (h.allow q)
  have hu := div_nonneg (square_pos u) h.window_pos.le
  have he : level Q L n * Chain.square u =
      level Q L (n+1) * Chain.square u + Chain.square u / window Q L := by
    unfold level
    push_cast
    ring
  rw [cost_step hk]
  have hw := mul_le_mul_of_nonneg_left (h.carry_bound hk q n)
    ((by norm_num : (0:ℝ) ≤ 1).trans h₁)
  have hr := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ 13*allowance s q Q + Chain.square u / window Q L /32 by positivity)
  dsimp [u] at he hr hu
  linarith only [he,hw,hr,mul_le_mul_of_nonneg_right h₁ (hk.energy_pos (carry K q n)),
    h.step_bound hk q (carry K q n),h.allow q,ha,hu,hk.energy_pos (carry K q n)]

end Sweep.Chain
