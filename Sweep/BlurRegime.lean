module

public import Sweep.BlurSizes

/-! # Constants for the fixed-temperature spatial estimates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000



structure Regime (a p C m : ℕ) (w : ℝ) (j : ℕ) : Prop where
  second : Wide a C m w 400000 j
  fourth : Wide a C m w 600000 j
  cut : Wide a C m w 5000000 j
  spectra : Wide p C m w 250000000000 j

theorem regime_eventually (a p C m : ℕ) (w : ℝ) :
    ∀ᶠ j : ℕ in atTop, Regime a p C m w j := by
  filter_upwards [wide_eventually a C m w 400000,wide_eventually a C m w 600000,
    wide_eventually a C m w 5000000,wide_eventually p C m w 250000000000]
    with j h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

def spectrumCost (j : ℕ) : ℝ := 13+2197*Weighted.tailCap j 2 10
def proxyCost (j : ℕ) : ℝ := Weighted.tailCap j 4 10 + 12
def uniformCost (j : ℕ) : ℝ := 4*spectrumCost j + 6*proxyCost j + 16

theorem cap_pos (j k : ℕ) : 0 ≤ Weighted.tailCap j k 10 := by
  unfold Weighted.tailCap
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity))

theorem spectrum_pos (j : ℕ) : 0 ≤ spectrumCost j :=
  add_nonneg (by norm_num) (mul_nonneg (by norm_num) (cap_pos _ _))

theorem proxy_pos (j : ℕ) : 0 ≤ proxyCost j := add_nonneg (cap_pos _ _) (by norm_num)

theorem spectrum_uniform (j : ℕ) : spectrumCost j ≤ uniformCost j := by
  unfold uniformCost
  linarith only [spectrum_pos j,proxy_pos j]

theorem uniform_pos (j : ℕ) : 0 ≤ uniformCost j :=
  (spectrum_pos _).trans (spectrum_uniform _)

end Mott.Scene
