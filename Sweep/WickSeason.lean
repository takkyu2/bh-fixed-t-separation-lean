module

public import Sweep.WickLevel

/-! # Uniform constants for a fixed coupling and temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000


variable {e l : ℕ}


structure Season (a p C m : ℕ) (w : ℝ) (j : ℕ) : Prop where
  base : Regime a p C m w j
  heavy : Wide a C m w ((9*orderNeeded+2)*5000000) j

theorem season_eventually (a p C m : ℕ) (w : ℝ) :
    ∀ᶠ j : ℕ in atTop, Season a p C m w j := by
  filter_upwards [regime_eventually a p C m w,wide_eventually a C m w
    ((9*orderNeeded+2)*5000000)] with j h₁ h₂ using ⟨h₁,h₂⟩

def pathMoment (j k : ℕ) : ℝ := 686^k * Weighted.tailCap j (9*k) 16
def bareCost (j : ℕ) : ℝ :=
  2*uniformCost j + 2*8 + Weighted.tailCap j 2 10 * (j:ℝ)^80000004
def jointCost (j : ℕ) : ℝ := bareCost j + (Weighted.tailCap j 4 10 + pathMoment j orderNeeded)

theorem pathMoment_nn (j k : ℕ) : 0 ≤ pathMoment j k := by
  unfold pathMoment Weighted.tailCap
  exact mul_nonneg (by positivity) (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)))

theorem bareCost_nn (j : ℕ) : 0 ≤ bareCost j := by
  have hu := uniform_pos j
  have := cap_pos j 2
  unfold bareCost
  positivity

theorem jointCost_nn (j : ℕ) : 0 ≤ jointCost j :=
  add_nonneg (bareCost_nn _) (add_nonneg (cap_pos _ _) (pathMoment_nn _ _))

theorem Season.two (h : Season a p C m w j) : 2 ≤ j :=
  le_trans (by decide) h.base.spectra.base

theorem Season.pos (h : Season a p C m w j) : 1 ≤ j := h.base.spectra.pos

end Mott.Scene
