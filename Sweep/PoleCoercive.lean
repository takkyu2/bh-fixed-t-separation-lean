module

public import Sweep.PoleSolution

/-! # Uniform work of the resolvent on the physical sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable (U : P.Potential n)

variable (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n) (hf : P.family C p n)


def workLimit (j : ℕ) := 4*(forceCost j)^2+2

theorem workLimit_nn (j : ℕ) : 0 ≤ workLimit j := by unfold workLimit; positivity

private theorem two_terms {s b c z r x : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ≤ 1/2) (hx : x ≤ 1) (hs : s = b + (1-r)/2*c)
    (hu : |s| ≤ z*Real.sqrt c + Real.sqrt x*Real.sqrt b) :
    s ≤ 4*z^2+2 := by
  have h₁ : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx
  have h₂ := mul_le_of_le_one_left (Real.sqrt_nonneg b) h₁
  have h₃ := sq_nonneg (Real.sqrt c-4*z)
  have h₄ := sq_nonneg (Real.sqrt b-1)
  rw [sub_sq,Real.sq_sqrt hc] at h₃
  rw [sub_sq,Real.sq_sqrt hb] at h₄
  linarith only [h₂,h₃,h₄,(le_abs_self _).trans hu,hs,mul_le_mul_of_nonneg_right hr hc]

include h hp hs hf in
theorem work_limit (hd : P.driftBill n i ≤ 1) :
    P.work i (P.answer n i) ≤ workLimit j := by
  have h₀ := P.hi.fits.small
  exact two_terms (mul_nonneg h₀.le (P.mass_nn _)) (P.dissipation_nn _)
    P.hi.fits.upper hd (P.answer_sum i) (P.work_bound (P.answer n i) h hp hs hf i)

theorem answer_control (i : Axis) (n : ℕ) :
    P.A.r * P.mass (P.answer n i) ≤ P.work i (P.answer n i) ∧
      P.dissipation (P.answer n i) ≤ 4 * P.work i (P.answer n i) := by
  rw [P.answer_sum]
  have hq := P.hi.fits.upper
  have hd := P.dissipation_nn (P.answer n i)
  have hm := mul_nonneg P.hi.fits.small.le (P.mass_nn (P.answer n i))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) hd)
  linarith only [hm,mul_le_mul_of_nonneg_right hq hd]

end Mott.Scene.Trial
