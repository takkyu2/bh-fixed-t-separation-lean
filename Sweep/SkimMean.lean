module

public import Sweep.SkimTerm

/-! # Uniform first moment of the residual on a random spatial fiber -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable (P : Trial cal s r w a L K) {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {c ε z : ℝ} {U : P.Potential n}


theorem sumSquares_cost (n : ℕ) (i : Axis) :
    (P.root n).eval (P.sumSquares i) ≤ P.mass (P.answer n i) := by
  rw [P.mean,mass]
  refine eval_mono _ fun x _ => div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ ((P.markov x).flip.square_step _)
  exact le_of_eq (sum_fiberwise univ (P.site x) (fun y => (P.redist n i x y)^2))

theorem unpaid_cost (hc : (P.root n).eval (P.stress (P.answer n i)) ≤ c)
    (hw : P.work i (P.answer n i) ≤ z) :
    (P.root n).eval (P.unpaid i) ≤ (z+c)/(L:ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L)),← eval_right]
  refine (eval_mono _ fun x _ => P.unpaid_point i x).trans ?_
  rw [eval_add,eval_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (P.sumSquares_cost n i)
    P.hi.fits.small.le).trans ((P.answer_control i n).1.trans hw))
    ((eval_mono _ fun x _ => P.count_small (P.answer n i) x).trans hc)

end Mott.Scene.Trial
