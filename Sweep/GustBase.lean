module

public import Sweep.ProjectionResult

/-! # A common integrable bound for local counts and corrector slopes -/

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


def stress (y : Root τ L K n m d) :=
  1 + (P.load y:ℝ)^8 + P.weight y ^ 4 + P.budgetAt U y

def incline (y : Root τ L K n m d) :=
  Real.sqrt (P.weight y * P.budgetAt U y)

theorem stress_one (y : Root τ L K n m d) : 1 ≤ P.stress U y := by
  have h₁ := P.budgetAt_nn U y
  unfold stress
  exact ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right h₁)

theorem stress_nn (y : Root τ L K n m d) : 0 ≤ P.stress U y :=
  zero_le_one.trans (P.stress_one U y)

theorem incline_nn (y : Root τ L K n m d) : 0 ≤ P.incline U y := Real.sqrt_nonneg _

theorem slot_incline (hx : P.regular x) (a : P.bulk x) :
    |U x a - P.baseValue U (P.site x a,x)| ≤ P.incline U (P.site x a,x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,budgetAt,ite_eq_left hx]
  exact (P.charts x hx).slot (P.markov x) (P.base_read U hx) a

theorem edge_incline (x : Scene τ L K n m d) (hu : separation u v ≤ 1) :
    |P.baseValue U (u,x) - P.baseValue U (v,x)| ≤
      P.incline U (u,x) + P.incline U (v,x) := by
  have he := split_step (e:=1) (mul_nonneg (P.weight_nn _) (P.budgetAt_nn U _))
    (mul_nonneg (P.weight_nn _) (P.budgetAt_nn U _)) ((P.base_tame U).2 x u v hu)
  simpa only [one_mul,abs_one,incline] using he

theorem north_incline (i : Axis) (y : Root τ L K n m d) :
    |north (P.baseValue U) i y| ≤ P.incline U (slid (ahead 0 i) y) + P.incline U y := by
  refine P.edge_incline U y.2 ?_
  rw [← advance_add,add_zero,sep_symm]
  simpa using (ahead_sep y.1 y.1 i).2

end Mott.Scene.Trial
