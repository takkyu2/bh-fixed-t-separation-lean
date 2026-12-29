module

public import Sweep.RidgePacket

/-! # A vanishing coefficient for the spatial trace beyond any growing cutoff -/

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
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

def multiplier (Q D : ℕ) := Q * (1024001 * ((D:ℝ)+3))
def decay (Q D z : ℕ) := 2*(decayFactor Q D + 1) / z
def balance (Q D z : ℕ) := 4 * (decay Q D z)^2 * multiplier Q D

theorem multiplier_pos (D : ℕ) (hq : 1 ≤ Q) : 0 < multiplier Q D := by
  unfold multiplier
  positivity

theorem decay_pos (Q D : ℕ) (hz : 1 ≤ z) : 0 < decay Q D z := by
  have := decay_nonneg Q D
  unfold decay
  positivity

theorem Compare.spatial (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hz : 1 ≤ z) (hS : ∀ j ∈ S, z^32 ≤ j+1 ∧ j+1 ≤ window Q L)
    {a : ℕ → ℝ} (ha : ∀ j ∈ S, |a j| ≤ 1) (i : Axis) :
    normCost s (packet K (q₃ i) S a) ≤ balance Q D z * journey s q₃ Q := by
  have hp := decay_pos Q D hz
  have hq := multiplier_pos D hc.1
  refine le_trans (from_tests s _ (a := decay Q D z * journey s q₃ Q) (mul_pos hp hq) ?_)
    (le_of_eq (by unfold balance; ring))
  intro f
  refine (packet_test ha K _ (f ∘ s)).trans ((hc.tail_test hk hs hd hz hS f i).trans ?_)
  have hh : 2*(decayFactor Q D * price s q₃ Q D f) / z ≤ decay Q D z * price s q₃ Q D f := by
    rw [decay,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [price_pos s q₃ Q D f]) (Nat.cast_nonneg _)
  refine hh.trans ((mul_le_mul_of_nonneg_left (hc.price_test q₃ D f) hp.le).trans_eq ?_)
  unfold multiplier
  ring

end Sweep.Chain
