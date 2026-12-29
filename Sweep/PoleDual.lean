module

public import Sweep.PoleCost

/-! # A uniform dual estimate with the constant mode separated -/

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


def forceCost (j : ℕ) :=
  (Real.sqrt (loadCost j) + 36*remaining j 0) * Real.sqrt pathPrice

theorem forceCost_nn (j : ℕ) : 0 ≤ forceCost j := by
  unfold forceCost
  have := remaining_nn j 0
  positivity

include h hp hs hf in
theorem work_bound (i : Axis) :
    |P.work i U| ≤ forceCost j * Real.sqrt (P.dissipation U) +
      Real.sqrt (P.driftBill n i) * Real.sqrt (P.A.r * P.mass U) := by
  have he := P.dual h hp hs hf (P.base_tame U) (Real.sqrt_nonneg _) (P.budgetAt_price U) i
  let a := P.pair (P.current i) (P.baseValue U)
  let b := P.pair (constantMode (P.current i)) (P.baseValue U)
  have h₀ := abs_sub_le (P.work i U) b 0
  simp only [sub_zero] at h₀
  refine h₀.trans ?_
  refine add_le_add ((abs_sub_le (P.work i U) a b).trans
    ((add_le_add (P.lift_charge U h hp hf i) he).trans_eq ?_)) (P.mode_pair U i)
  rw [Real.sqrt_mul pathPrice_pos,forceCost]
  ring

end Mott.Scene.Trial
