module

public import Sweep.MintFactor
public import Sweep.ChordSetup
public import Sweep.DuoLimit

/-! # Simultaneous signed estimates for the same physical timing and marked records -/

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

variable {b j C : ℕ}

variable {t : ℝ}
open Sweep.Grains


theorem aligned (ht : t ∈ Set.Icc (0:ℝ) 1) (e : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ (K : ℕ) [NeZero K] [NeZero L], ∀ (a : ℕ)
      (P : B.Trials a L K) (i : Axis), ∀ᶠ n in atTop,
        P.alignedMoment v G t i e n (residue v G t L + beadSlack L) := by
  filter_upwards [B.bead e] with L hl
  intro K iK iL a P i
  have ha (β : ℝ) (hb : |β| ≤ 1) :
      ∀ᶠ n in atTop, (P.law n).eval (premium t) + β * P.tiltMoment n i e -
          (residue v G t L + β*(Sweep.Grains.moment v G e i L/L)) ≤ beadSlack L := by
    filter_upwards [hl K P.capacity i t β ht hb] with n hn
    have he := signed_eq (n:=n) P.hw P.hi.fits.small P.hi.fits.upper
      P.two P.side P.capacity B.T B.E i t β e
    have hL := NeZero.pos L
    rw [← P.rate,← he,expected_eq (NeZero.pos L) v B.positive,add_div,
      mul_div_cancel_left₀ _ (by positivity),mul_div_assoc β] at hn
    exact hn
  filter_upwards [ha 1 (by norm_num),ha (-1) (by norm_num)] with n hp hm
  have hq : 0 ≤ (P.law n).eval (premium t) := Weighted.eval_nonneg _ fun _ _ => abs_nonneg _
  unfold Trial.alignedMoment
  rw [abs_le]
  exact ⟨by linarith only [hp,hm], by linarith only [hm,hq], by linarith only [hp,hq]⟩

end Mott.Profile.Setup
