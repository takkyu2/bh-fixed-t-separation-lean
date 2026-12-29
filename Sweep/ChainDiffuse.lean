module

public import Sweep.ChainCooling

/-! # Forward and backward diffusion from the cubic Nash inequality -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {a : ℝ} {B L r : ℕ}

def Nash (K : Matrix X X ℝ) (L : ℕ) (a : ℝ) (B : ℕ) :=
  ∀ r : ℕ, 1 ≤ r → r ≤ L → ∀ u : X → ℝ, (∀ x, 0 ≤ u x) → ∑ x, u x = 1 →
    square u ≤ a / (r:ℝ)^3 + B*(r:ℝ)^2 * energy K u

theorem Nash.flip (h : Nash K L a B) : Nash Kᵀ L a B := by
  intro r hr hl u hu he
  rw [energy_flip]
  exact h r hr hl u hu he

variable [DecidableEq X]

def sizeAt (K : Matrix X X ℝ) (y : X) (j : ℕ) := square fun x => (slow K ^ j) x y

theorem Markov.step_size (hk : Markov K) (y : X) (j : ℕ) :
    sizeAt K y (j+1) + energy K (fun x => (slow K^j) x y) / 4 ≤ sizeAt K y j := by
  unfold sizeAt
  rw [pow_succ']
  exact hk.dissipate (fun x => (slow K^j) x y)

theorem Markov.antitone (hk : Markov K) (y : X) : Antitone (sizeAt K y) :=
  antitone_nat_of_succ_le fun j =>
    (le_add_of_nonneg_right (div_nonneg (hk.energy_pos _) (by norm_num : (0:ℝ) ≤ 4))).trans
      (hk.step_size y j)

theorem Nash.column (h : Nash K L a B) (hk : Markov K)
    (ha : 1 ≤ a) (hb : 1 ≤ B) (hr : 1 ≤ r) (hl : r ≤ L) (hj : clock B r ≤ j) (y : X) :
    square (fun x => (slow K ^ j) x y) ≤ 2*a / (r:ℝ)^3 := by
  refine (hk.antitone y hj).trans
    (cooling (hk.antitone y) ?_ (fun _ => square_pos _) ha hb ?_ hr hl)
  · simp [sizeAt,square,Matrix.one_apply]
  intro s hs hsl i
  have hh := hk.slow_markov.pow i
  refine (h s hs hsl _ (fun x => hh.1 x y) (hh.2.2 y)).trans (add_le_add le_rfl ?_)
  have he := hk.step_size y i
  have hp : 0 ≤ B*(s:ℝ)^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left he hp]

theorem Nash.row (h : Nash K L a B) (hk : Markov K)
    (ha : 1 ≤ a) (hb : 1 ≤ B) (hr : 1 ≤ r) (hl : r ≤ L) (hj : clock B r ≤ j) (x : X) :
    square (fun y => (slow K ^ j) x y) ≤ 2*a / (r:ℝ)^3 := by
  have hu := h.flip.column hk.flip ha hb hr hl hj x
  rwa [← slow_flip,← transpose_pow] at hu

end Sweep.Chain
