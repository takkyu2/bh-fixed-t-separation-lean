module

public import Sweep.GustBound

/-! # Small first-moment error of truncating a test gradient -/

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

variable {b₀ c z : ℝ} {y : Root τ L K n m d}


def ceilingSlope (b : ℝ) := 4*b^3

theorem keep_gap (h : 0 < b₀) (i : Axis) (y : Root τ L K n m d) :
    |north (P.baseValue U) i y - keepSlope (ceilingSlope b₀) (P.baseValue U) i y| ≤
    2 * (((1+P.stress U (slid (ahead 0 i) y)) + (1+P.stress U y))/b₀) := by
  have he := (P.north_incline U i y).trans
    (add_le_add (P.incline_cap U h _) (P.incline_cap U h _))
  rw [keepSlope,ceilingSlope,add_div]
  split
  · rw [sub_self,abs_zero]
    have h₁ := P.stress_nn U (slid (ahead 0 i) y)
    have := P.stress_nn U y
    positivity
  rename_i hn
  rw [sub_zero]
  linarith only [he,lt_of_not_ge hn]

theorem keep_mean (he : (P.root n).eval (P.stress U) ≤ c)
    (h : 0 < b₀) (i : Axis) :
    (P.root n).eval (fun x =>
      |north (P.baseValue U) i x - keepSlope (ceilingSlope b₀) (P.baseValue U) i x|) ≤
    4*(1+c)/b₀ := by
  refine ((P.root n).eval_mono fun y _ => P.keep_gap U h i y).trans ?_
  simp only [Weighted.eval_mul,Weighted.eval_div,Weighted.eval_add,P.slide_eval,
    Weighted.const_eval _ (P.normal _)]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [he]) h.le

end Mott.Scene.Trial
