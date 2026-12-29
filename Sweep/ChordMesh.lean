module

public import Sweep.ChordRead
public import Sweep.TileTrial

/-! # Volume normalization of the two mesh observables -/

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

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}


def bill (n : ℕ) (i : Axis) :=
  (P.law n).eval (Scene.energy P.hi.fits.small P.hi.fits.upper i) / (L:ℝ)^3

def driftBill (n : ℕ) (i : Axis) :=
  (P.law n).eval (fun x => net i x ^ 2) / (L:ℝ)^3

def reports (v g : ℝ) (n : ℕ) (i : Axis) :=
  |2*(Sweep.I v g i L/L)-P.bill n i| ≤ powerError L ∧ P.driftBill n i ≤ powerError L

theorem drift_nn (i : Axis) (n : ℕ) : 0 ≤ P.driftBill n i :=
  div_nonneg (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _) (by positivity)

theorem error_limit (L : ℕ) [NeZero L] : powerError L ≤ 1 := by
  have h : (1:ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L : 1 ≤ L)
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow h (by norm_num))

theorem reports_small {v g : ℝ} (h : P.reports v g n i) : P.driftBill n i ≤ 1 :=
  h.2.trans (error_limit L)

end Mott.Scene.Trial
