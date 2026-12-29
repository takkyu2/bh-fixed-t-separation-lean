module

public import Sweep.ShuttleTask

/-! # Averaging a finite family of functions on a common slot set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Weighted
variable {Ω Ξ X : Type} [Fintype X] {L : ℕ}
  {P : Weighted Ω} {Q : Weighted Ξ} {f : Ω → X → ℝ} {g : Ξ → X → ℝ}
  {a : Ω → ℝ} {b : Ξ → ℝ} {s : X → Site L} {K : Matrix X X ℝ} {u : Site L}


def columnMean (P : Weighted Ω) (f : Ω → X → ℝ) (x : X) :=
  P.eval (fun y => f y x)

theorem collected_mean (P : Weighted Ω) (s : X → Site L) (f : Ω → X → ℝ) (u : Site L) :
    collectAt s (columnMean P f) u = P.eval (fun y => collectAt s (f y) u) := by
  unfold collectAt columnMean
  exact (eval_sum _ _ (fun x y => f y x)).symm

theorem balance_mean (P : Weighted Ω) (K : Matrix X X ℝ) (f : Ω → X → ℝ) (x : X) :
    balanceAt K (columnMean P f) x = P.eval (fun y => balanceAt K (f y) x) := by
  simp only [balanceAt,mulVec,dotProduct,columnMean,eval_sub,← eval_mul]
  exact congrArg (_ - ·) (P.eval_sum univ (fun z y => Kᵀ x z * f y z)).symm

theorem balance_sub (K : Matrix X X ℝ) (f g : X → ℝ) (x : X) :
    balanceAt K (f-g) x = balanceAt K f x - balanceAt K g x := by
  rw [balanceAt,balanceAt,balanceAt,mulVec_sub,Pi.sub_apply,Pi.sub_apply]
  ring

theorem avg_difference (P : Weighted Ω) (Q : Weighted Ξ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    |P.eval a - Q.eval b| ≤ P.eval (fun y => |a y|) + Q.eval (fun y => |b y|) := by
  have he := abs_sub_le (P.eval a) 0 (Q.eval b)
  rw [sub_zero,zero_sub,abs_neg] at he
  exact he.trans (add_le_add (P.abs_eval _) (Q.abs_eval _))

theorem column_bound
    {F : X → ℝ} (he : ∀ x, F x = columnMean P f x - columnMean Q g x) :
    collectAt s (fun x => |F x|) u ≤
      P.eval (fun y => collectAt s (fun x => |f y x|) u) +
      Q.eval (fun y => collectAt s (fun x => |g y x|) u) := by
  rw [← collected_mean P s (fun y x => |f y x|),← collected_mean Q s (fun y x => |g y x|)]
  unfold collectAt
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [he]
  exact avg_difference _ _ _ _

end Mott.Spatial
