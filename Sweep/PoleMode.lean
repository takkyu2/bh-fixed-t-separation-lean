module

public import Sweep.PoleBase

/-! # The constant mode is controlled by the damping mass -/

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


theorem mode_square (n : ℕ) (i : Axis) :
    (P.root n).eval (fun x => constantMode (P.current i) x ^ 2) ≤
      P.driftBill n i / (L:ℝ)^3 := by
  refine le_trans ((P.root n).eval_mono fun x _ => P.mode_bound x.2 i x.1) ?_
  rw [P.marginal (fun x => (net i x / (L:ℝ)^3)^2)]
  simp only [driftBill,div_pow,Weighted.eval_div]
  exact le_of_eq (by ring)

theorem mode_pair (i : Axis) :
    |P.pair (constantMode (P.current i)) (P.baseValue U)| ≤
      Real.sqrt (P.driftBill n i) * Real.sqrt (P.A.r * P.mass U) := by
  have hq := P.hi.fits.small
  have hu := P.mass_nn U
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (P.drift_nn _ _),Real.sq_sqrt (by positivity)]
  refine ((P.root n).cauchy (constantMode (P.current i)) (P.baseValue U)).trans ((mul_le_mul (P.mode_square n i) (P.base_square U)
    (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _) (div_nonneg
      (P.drift_nn i n) (by positivity))).trans_eq ?_)
  rw [P.hi.density,Window.coarse]
  ring

end Mott.Scene.Trial
