module

public import Sweep.PoleLift

/-! # Averaged cost of replacing slot values by their spatial representatives -/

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


def loadCost (j : ℕ) := Weighted.tailCap j 4 10 + pathMoment j 2
theorem loadCost_nn (j : ℕ) : 0 ≤ loadCost j := add_nonneg (cap_pos _ _) (pathMoment_nn _ _)

private theorem cross_le (x y : ℝ) : x^2 * y ≤ x^4 + y^2 := by
  linarith only [sq_nonneg (x^2-y),sq_nonneg (x^2),sq_nonneg y]

include h hp hf in
theorem load_price :
    P.pairedPower (n:=n) (fun z => (P.load z:ℝ)) 0 * ((1:ℕ):ℝ)^2 ≤ (Real.sqrt (loadCost j))^2 := by
  have ha := P.access_of_family hf
  have h₁ := P.load_moment ha 4 h.base.fourth
  have h₂ := P.weight_moment ha hp 2 (h.heavy.reduce_power (by decide))
  rw [Real.sq_sqrt (loadCost_nn _)]
  simp only [pairedPower,slid,add_zero,Prod.mk.eta,Nat.cast_one,one_pow,mul_one]
  rw [loadCost,pathMoment]
  refine le_trans ?_ (add_le_add h₁ h₂)
  rw [← Weighted.eval_add]
  exact Weighted.eval_mono _ fun z _ => cross_le _ _

theorem budgetAt_price :
    (P.root n).eval (P.budgetAt U) ≤ (Real.sqrt (pathPrice * P.dissipation U))^2 := by
  rw [Real.sq_sqrt (mul_nonneg pathPrice_pos (P.dissipation_nn U))]
  exact P.budgetAt_sum U

include h hp hf in
theorem lift_charge (i : Axis) :
    |P.work i U - P.pair (P.current i) (P.baseValue U)| ≤
      Real.sqrt (loadCost j) * Real.sqrt (pathPrice * P.dissipation U) := by
  have he := P.price_shift (P.budgetAt_nn U) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (P.budgetAt_price U) (P.load_price h hp hf)
  refine (P.lift_error U i).trans ?_
  simpa only [Nat.cast_one,mul_one,slid,add_zero,Prod.mk.eta] using he

end Mott.Scene.Trial
