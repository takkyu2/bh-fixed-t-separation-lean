module

public import Sweep.RationRate
public import Sweep.ViewerTrial

/-! # A bounded weight on a marked scene leaves the spatial estimates intact -/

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


def allot (F : Root τ L K n m d → ℝ) (y : Root τ L K n m d) :=
  W y.2 * F y

theorem modified {F H : Root τ L K n m d → ℝ} (h : P.tame F H)
    (hW : ∀ x, W x ∈ Set.Icc (0:ℝ) 1) : P.tame (allot W F) H := by
  refine ⟨h.1,fun x u v huv => ?_⟩
  simp only [allot,← mul_sub,mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hW x).1 (hW x).2)).trans (h.2 x u v huv)

include hW in
theorem mode_allot (i : Axis) :
    |P.pair (constantMode (P.current i)) (allot W (P.baseValue U))| ≤
      Real.sqrt (P.driftBill n i) * Real.sqrt (P.A.r * P.mass U) := by
  have hq := P.hi.fits.small
  have hu := P.mass_nn U
  have hb : (P.root n).eval (fun z => allot W (P.baseValue U) z ^ 2) ≤ marks L * P.mass U := by
    refine le_trans (eval_mono _ fun y _ => ?_) (P.base_square U)
    rw [allot,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hW _).1 (hW _).2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (P.drift_nn _ _),Real.sq_sqrt (by positivity)]
  refine ((P.root n).cauchy (constantMode (P.current i)) (allot W (P.baseValue U))).trans
    ((mul_le_mul (P.mode_square n i) hb (eval_nonneg _ fun _ _ => sq_nonneg _)
      (div_nonneg (P.drift_nn i n) (by positivity))).trans_eq ?_)
  rw [P.hi.density,Window.coarse]
  ring

def allotWork (i : Axis) (U : P.Potential n) :=
  (P.root n).eval (allot W (P.density i U))

theorem anchor_allot (i : Axis) (u : Site L) :
    (P.root n).eval (allot W (P.anchored U i u 0)) =
    P.allotWork W i U - P.pair (fun y => P.current i (slid u y)) (allot W (P.baseValue U)) := by
  have hs := P.slide_eval (allot W (P.density i U)) u
  unfold allot at hs
  simp only [slid] at hs
  unfold allotWork pair allot
  simp only [anchored,slid,add_zero,mul_sub,eval_sub,hs]
  congr 1
  exact eval_congr _ fun y _ => mul_left_comm _ _ _

theorem task_allot (i : Axis) :
    (P.root n).eval (allot W (P.taskAt U i b 0)) =
    P.allotWork W i U - P.pair (broad b (P.current i)) (allot W (P.baseValue U)) := by
  have he : allot W (P.taskAt U i b 0) = fun y =>
      (unif (Trio b)).eval fun z => allot W (P.anchored U i (hop L z) 0) y := by
    ext y
    simp only [allot,taskAt,zero_add,eval_mul]
  rw [he,eval_swap]
  simp only [P.anchor_allot,eval_sub,const_eval _ (unif_total _)]
  congr 1
  unfold pair
  rw [eval_swap]
  exact eval_congr _ fun y _ => by rw [eval_right,broad_hop]

end Mott.Scene.Trial
