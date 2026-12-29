module

public import Sweep.PoleDual

/-! # The adjoint renewal equation with zero extension off the good event -/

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


def answer (n : ℕ) (i : Axis) : P.Potential n := fun x =>
  if P.regular x then datum (P.bulk x)
    (leaving (circuit x) (P.spray x) (P.bulk x) (x.book.floorStep i))
  else fun _ => 0

def sourceAt (n : ℕ) (i : Axis) : P.Potential n := fun x =>
  if P.regular x then P.drive x i else fun _ => 0

theorem equation (x : Scene τ L K n m d) (i : Axis) :
    Tilt (P.network x)ᵀ (1-P.A.r) (P.sourceAt n i x) (P.answer n i x) := by
  by_cases hx : P.regular x
  · rw [answer,sourceAt,ite_eq_left hx,ite_eq_left hx]
    exact leaving_tilt (circuit x) (P.spray x) (P.cover x) (built x) (P.invariant x)
      (P.homogeneous x) (x.book.floorStep i)
  simp [answer,sourceAt,hx,Sweep.Chain.Tilt,Matrix.mulVec,dotProduct]

theorem answer_sum (i : Axis) :
    P.work i (P.answer n i) =
    P.A.r * P.mass (P.answer n i) + (1-P.A.r)/2 * P.dissipation (P.answer n i) := by
  rw [P.work_sum,mass,dissipation,← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_congr _ fun x _ => ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply congrArg (· / (L:ℝ)^3)
  have hh := (P.equation x i).sum (P.markov x).flip
  rw [energy_flip,sub_sub_cancel] at hh
  rw [hh]
  by_cases hx : P.regular x
  · simp [sourceAt,hx]
  simp [sourceAt,hx]

theorem answer_bill (n : ℕ) (i : Axis) :
    P.coreBill n i = 2*P.work i (P.answer n i) - P.mass (P.sourceAt n i) := by
  rw [coreBill,P.work_sum,mass,← Weighted.eval_mul,← Weighted.eval_sub]
  refine Weighted.eval_congr _ fun x _ => ?_
  rw [← mul_div_assoc,← sub_div]
  apply congrArg (· / (L:ℝ)^3)
  by_cases hx : P.regular x
  · simp only [keptEnergy,sourceAt,answer,hx,↓reduceIte,drive]
    rw [live_energy _ _ (P.cover x) (P.invariant x)]
    congr 2
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp [keptEnergy,sourceAt,hx,square]

end Mott.Scene.Trial
