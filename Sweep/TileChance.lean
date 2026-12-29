module

public import Sweep.TileLoss

/-! # Probabilities for the good graph and uniform averages over translations -/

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


theorem exceptional (h : P.paid n) :
    (P.law n).event (fun x => ¬P.regular x) ≤ 2/(L:ℝ)^12 := by
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [le_div_iff₀ (by positivity),Weighted.event_flag,← Weighted.eval_right]
  refine le_trans ((P.law n).eval_mono ?_) (P.loss_paid h)
  intro x _
  refine mul_le_mul_of_nonneg_left ?_ (flag_nonneg _)
  rw [show 12 = 3*4 by decide,pow_mul,← Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr x.book.floor_min) _

omit [DecidableEq τ] in
theorem marginal (f : Scene τ L K n m d → ℝ) :
    (P.root n).eval (fun x => f x.2) = (P.law n).eval f := by
  rw [root,rooted,Weighted.paired_eval]
  exact Weighted.const_eval _ (unif_total (Site L)) ((P.law n).eval f)

theorem exceptional_root (h : P.paid n) :
    (P.root n).event (fun x => ¬P.regular x.2) ≤ 2/(L:ℝ)^12 := by
  rw [Weighted.event_flag,P.marginal (fun x => flag (¬P.regular x))]
  exact P.exceptional h

omit [DecidableEq τ] in
theorem shifted (f : Root τ L K n m d → ℝ) (v : Site L) :
    (P.root n).eval (fun x => f (x.1+v,x.2)) = (P.root n).eval f := by
  rw [P.mean,P.mean]
  refine Weighted.eval_congr _ fun x _ => congrArg (· / (L:ℝ)^3) ?_
  exact Equiv.sum_comp (Equiv.addRight v) (fun u => f (u,x))

theorem count (x : Root τ L K n m d) (h : P.regular x.2) :
    countAt x.2.book.floorSite x.1 ≤ P.A.Q := h.1.1 _

theorem many (h : P.paid n) :
    (P.root n).event (fun x => P.A.Q < countAt x.2.book.floorSite x.1) ≤ 2/(L:ℝ)^12 :=
  ((P.root n).event_mono fun x _ he ht => he.not_ge (P.count x ht)).trans (P.exceptional_root h)

end Mott.Scene.Trial
