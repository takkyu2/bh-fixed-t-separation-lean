module

public import Sweep.Mint

/-! # An exact local formula for the weighted energy up to a low spatial mode -/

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

set_option exponentiation.threshold 2500000

open Patch Spatial.Bands Weighted
variable {p C j l b : ℕ} [NeZero b] {i : Axis} {u v : Site L}
  {v₀ g z δ : ℝ} (W : Scene τ L K n m d → ℝ) (U : P.Potential n)
  (hW : ∀ x, W x ∈ Set.Icc (0:ℝ) 1)


def whole (i : Axis) :=
  (P.law n).eval (fun x => W x * Scene.energy P.hi.fits.small P.hi.fits.upper i x) / (L:ℝ)^3

def central (i : Axis) :=
  (P.law n).eval (fun x => W x * P.keptEnergy x i / (L:ℝ)^3)

def credit (i : Axis) :=
  (P.law n).eval (fun x => W x * square (P.sourceAt n i x) / (L:ℝ)^3)

theorem work_allot (i : Axis) :
    P.allotWork W i U = (P.law n).eval fun x =>
      W x * (if P.regular x then ∑ y, U x y * P.drive x i y else 0) / (L:ℝ)^3 := by
  rw [allotWork,P.mean]
  refine eval_congr _ fun x _ => ?_
  simp only [allot,← mul_sum]
  by_cases hx : P.regular x
  · simp only [density,hx,↓reduceIte]
    rw [sum_fiberwise univ (P.site x) (fun y => U x y * P.drive x i y)]
  simp [density,hx]

theorem central_work (i : Axis) :
    P.central W i = 2*P.allotWork W i (P.answer n i) - P.credit W i := by
  rw [central,P.work_allot,credit,← eval_mul,← eval_sub]
  refine eval_congr _ fun x _ => ?_
  rw [← mul_div_assoc,← sub_div,mul_left_comm 2,← mul_sub]
  apply congrArg (fun y => W x * y / (L:ℝ)^3)
  by_cases hx : P.regular x
  · simp only [keptEnergy,sourceAt,answer,hx,↓reduceIte,drive]
    rw [live_energy _ _ (P.cover x) (P.invariant x)]
    congr 2
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp [keptEnergy,sourceAt,hx,square]

theorem rebate_allot (i : Axis) :
    (P.root n).eval (allot W (P.rebate n i 0)) = P.credit W i/2 := by
  have he : allot W (P.rebate n i 0) = fun y => allot W (P.density i (P.sourceAt n i)) y / 2 := by
    ext y
    simp only [allot,rebate,slid,add_zero,Prod.mk.eta,mul_div_assoc]
  rw [he,eval_div,← allotWork,P.work_allot,credit]
  refine congrArg (· / 2) (eval_congr _ fun x _ => ?_)
  by_cases hx : P.regular x
  · simp [square,sourceAt,hx,pow_two]
  simp [square,sourceAt,hx]

theorem revenue_allot (i : Axis) :
    (P.root n).eval (allot W (P.revenue n i b 0)) = P.central W i/2 -
      P.pair (broad b (P.current i)) (allot W (P.baseValue (P.answer n i))) := by
  have he : allot W (P.revenue n i b 0) = fun y =>
      allot W (P.taskAt (P.answer n i) i b 0) y - allot W (P.rebate n i 0) y := by
    ext y
    rw [allot,revenue,mul_sub]
    rfl
  rw [he,eval_sub,P.task_allot,P.rebate_allot,P.central_work]
  ring

end Mott.Scene.Trial
