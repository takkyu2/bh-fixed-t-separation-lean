module

public import Sweep.RidgeShort

/-! # One drift coefficient for the spatial current with an explicit error -/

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

def traceBase (Q D L z : ℕ) := 4 * immediate Q D (z^32) * ((Q:ℝ)*L^3)
def traceSmall (Q D L z : ℕ) := 256064 * traceCost Q L + 4 * balance Q D z

theorem Compare.spatial_trace (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hD : L ≤ 2^D) (hz : 1 ≤ z) (hl : z^32 ≤ L) (hr : Renew d K M)
    (hd : 1/2 ≤ d) (he : d < 1) (i : Axis) :
    normCost s (difference M d (q₃ i)) ≤
      traceBase Q D L z + traceSmall Q D L z * journey s q₃ Q := by
  have hh := hc.spatial_short hk hs hD hz hl hd he i
  have ht := (hc.spatial_long hk hr hd he (q₃ i)).trans (mul_le_mul_of_nonneg_left
    (hc.axis_budget q₃ i) (by unfold traceCost; positivity))
  have hp : 0 ≤ immediate Q D (z^32) := by unfold immediate multiplier; positivity
  have hu := mul_le_mul_of_nonneg_left hc.count hp
  have hq := norm_join s (remainder K M d Q L (q₃ i))
    (packet K (q₃ i) (range (window Q L)) (stages d))
  rw [show remainder K M d Q L (q₃ i) + packet K (q₃ i) (range (window Q L)) (stages d) =
    difference M d (q₃ i) by rw [remainder,sub_add_cancel]] at hq
  unfold traceBase traceSmall
  linarith only [hq,ht,hh,hu]

end Sweep.Chain
