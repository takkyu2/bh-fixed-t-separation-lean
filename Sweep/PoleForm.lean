module

public import Sweep.KnotPrice
public import Sweep.GroveSquare

/-! # Test potentials on the surviving states and their spatial representatives -/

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


abbrev Potential (n : ℕ) := ∀ x : Scene τ L K n m d, P.bulk x → ℝ

def mass (U : P.Potential n) :=
  (P.law n).eval (fun x => square (U x) / (L:ℝ)^3)

def dissipation (U : P.Potential n) :=
  (P.law n).eval (fun x => Sweep.Chain.energy (P.network x) (U x) / (L:ℝ)^3)

def baseValue (U : P.Potential n) (z : Root τ L K n m d) :=
  if hx : P.regular z.2 then ((P.charts z.2 hx).sample (U z.2)).choose z.1 else 0

def budgetAt (U : P.Potential n) (z : Root τ L K n m d) :=
  if P.regular z.2 then localD (P.network z.2) (P.site z.2) (U z.2) z.1 (P.radius z)
  else 0

def density (i : Axis) (U : P.Potential n) (z : Root τ L K n m d) :=
  if P.regular z.2 then
    ∑ y ∈ univ.filter (fun y => P.site z.2 y = z.1), U z.2 y * P.drive z.2 i y
  else 0

def work (i : Axis) (U : P.Potential n) := (P.root n).eval (P.density i U)

variable (U : P.Potential n)

theorem mass_nn : 0 ≤ P.mass U :=
  Weighted.eval_nonneg _ fun _ _ => div_nonneg (square_pos _) (by positivity)

theorem dissipation_nn : 0 ≤ P.dissipation U :=
  Weighted.eval_nonneg _ fun _ _ => div_nonneg ((P.markov _).energy_pos _) (by positivity)

theorem budgetAt_nn (z : Root τ L K n m d) : 0 ≤ P.budgetAt U z := by
  rw [budgetAt]
  split
  · exact localD_pos (P.markov _) _ _ _ _
  exact le_rfl

theorem base_read (hx : P.regular x) :
    Spatial.readings (P.site x) (U x) (fun o => P.baseValue U (o,x)) := by
  simp only [baseValue,dite_eq_left hx]
  exact ((P.charts x hx).sample _).choose_spec

theorem work_sum (i : Axis) :
    P.work i U = (P.law n).eval fun x =>
      (if P.regular x then ∑ y, U x y * P.drive x i y else 0) / (L:ℝ)^3 := by
  rw [work,P.mean]
  refine Weighted.eval_congr _ fun x _ => ?_
  by_cases hx : P.regular x
  · simp only [density,hx,↓reduceIte]
    exact congrArg (· / (L:ℝ)^3) (sum_fiberwise univ (P.site x) (fun y => U x y * P.drive x i y))
  simp [density,hx]

end Mott.Scene.Trial
