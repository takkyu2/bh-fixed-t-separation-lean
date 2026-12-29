module

public import Sweep.GustBase

/-! # Three elementary square inequalities control all truncated products -/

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


private theorem young {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (b z : ℝ) :
    b * (z * Real.sqrt (w*x)) ≤ x + z^8 + w^4 + b^4 := by
  have hh := sq_nonneg (b*z*Real.sqrt w - Real.sqrt x)
  rw [sub_sq,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt hx] at hh
  rw [Real.sqrt_mul hw]
  linarith only [hh,sq_nonneg (z^2*w - b^2),sq_nonneg (z^4-w^2),hx,
    sq_nonneg (z^4),sq_nonneg (w^2),sq_nonneg (b^2)]

theorem young_incline (h : 0 < b₀) (hy : z^8 ≤ c) (y : Root τ L K n m d) :
    z * P.incline U y ≤ (c + P.stress U y)/b₀ + b₀^3 := by
  rw [← sub_le_iff_le_add,le_div_iff₀ h,stress,incline]
  linarith only [young (P.weight_nn y) (P.budgetAt_nn U y) b₀ z,hy,
    show 0 ≤ (P.load y:ℝ)^8 by positivity]

theorem count_stress (y : Root τ L K n m d) :
    (P.load y:ℝ)^8 ≤ P.stress U y := by
  unfold stress
  linarith only [P.budgetAt_nn U y,show 0 ≤ P.weight y ^ 4 by positivity]

theorem incline_cap (h : 0 < b₀) (y : Root τ L K n m d) :
    P.incline U y ≤ (1 + P.stress U y)/b₀ + b₀^3 := by
  simpa only [one_mul] using P.young_incline U (z:=1) h (by norm_num : (1:ℝ)^8 ≤ 1) y

theorem mixed_cap (h : 0 < b₀) (x y : Root τ L K n m d) :
    (P.load x:ℝ) * P.incline U y ≤ (P.stress U x + P.stress U y)/b₀ + b₀^3 :=
  P.young_incline U h (P.count_stress U x) y

end Mott.Scene.Trial
