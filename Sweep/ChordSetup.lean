module

public import Sweep.ChordMesh
public import Sweep.TileResult

/-! # A common calendar for the renewal error and the residual mode -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile.Setup
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked
open Wind Wind.Resolvent Sweep.FilmEnergy
variable {v G : ℝ} (B : Setup v G)
include B
set_option exponentiation.threshold 200000

open Scene
variable {a L K : ℕ} [NeZero K] [NeZero L]


theorem readings :
    ∀ᶠ L : ℕ in atTop, ∀ (K : ℕ) [NeZero K] [NeZero L], ∀ (a : ℕ)
      (P : B.Trials a L K) (i : Axis), ∀ᶠ n in atTop, P.reports v G n i := by
  filter_upwards [B.factor] with L hl
  intro K iK iL a P i
  filter_upwards [hl K P.capacity i (some true),hl K P.capacity i none] with n h₁ h₂
  have he := renew_eq (n:=n) P.hw P.hi.fits.small P.hi.fits.upper
    P.two P.side P.capacity B.T B.E i
  have hu := net_eq (n:=n) P.hw P.hi.fits.small P.hi.fits.upper
    P.two P.side P.capacity B.T B.E i
  rw [← P.rate,← he] at h₁
  rw [← P.rate,← hu,Window.multiplier,zero_mul,zero_sub,abs_neg] at h₂
  exact ⟨h₁,le_trans (le_abs_self _) h₂⟩

end Mott.Profile.Setup
