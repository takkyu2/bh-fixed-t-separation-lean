module

public import Mott.Coefficient

/-! # A reverse bound on the variance from single-charge moves -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {a b v u : ℝ}

theorem Slides.charge_spread (h : P.Slides Q X Y b) (hb : 0 < b) (a : ℝ) :
    P.eval X ≤ 2*b * P.eval (fun z => ((Q z:ℝ)-a)^2) := by
  have hm : P.eval (fun z => X z * ((Q z:ℝ)-a)) + P.eval X =
      P.eval (fun z => Y z * ((Q z:ℝ)-a)) := by
    rw [← P.eval_add,← h.balance (fun l => (l:ℝ) - a)]
    refine P.eval_congr fun z _ => ?_
    push_cast
    ring
  have hc := h.exchange_variance
  have hp : 0 ≤ 4*b^2 * P.eval (fun z => ((Q z:ℝ)-a)^2) +
      4*b * (P.eval (fun z => X z * ((Q z:ℝ)-a)) -
        P.eval (fun z => Y z * ((Q z:ℝ)-a))) + P.eval (fun z => (X z - Y z)^2) := by
    rw [← P.eval_mul,← P.eval_sub,← P.eval_mul,← P.eval_add,← P.eval_add]
    refine P.eval_nonneg fun z _ => ?_
    linarith only [sq_nonneg (2*b*((Q z:ℝ)-a) + X z - Y z)]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hp,hc,congrArg (fun d => b*d) hm]

end Mott.Weighted

