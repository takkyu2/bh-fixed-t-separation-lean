module

public import Sweep.AlbumCost

/-! # Commuting the common conditional difference with a local work functional -/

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


def workPart (s : X → Site L) (q : X → ℝ) (o : Site L) (f : X → ℝ) (c : ℝ) :=
  collectAt s (fun x => q x * (f x - c)) o

theorem column_part (P : Weighted Ω) (Q : Weighted Ξ)
    (s : X → Site L) (q : X → ℝ) (o : Site L)
    (f : Ω → X → ℝ) (g : Ξ → X → ℝ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    workPart s q o (columnMean P f - columnMean Q g) (P.eval a - Q.eval b) =
      P.eval (fun y => workPart s q o (f y) (a y)) -
      Q.eval (fun y => workPart s q o (g y) (b y)) := by
  unfold workPart collectAt
  rw [eval_sum P _ (fun x y => q x * (f y x - a y)),
    eval_sum Q _ (fun x y => q x * (g y x - b y)),← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [columnMean,Pi.sub_apply,eval_mul,eval_sub]
  ring

open Scene.Trial
variable [NeZero L]

def windowPart (s : X → Site L) (q : X → ℝ) (o u : Site L) (d : ℕ) (f : X → ℝ) (c : ℝ) :=
  (unif (Trio d)).eval fun l => workPart s q (o+(u+hop L l)) f c

theorem window_difference (P : Weighted Ω) (Q : Weighted Ξ)
    (s : X → Site L) (q : X → ℝ) (o u : Site L) (d : ℕ)
    (f : Ω → X → ℝ) (g : Ξ → X → ℝ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    windowPart s q o u d (columnMean P f - columnMean Q g) (P.eval a - Q.eval b) =
      P.eval (fun y => windowPart s q o u d (f y) (a y)) -
      Q.eval (fun y => windowPart s q o u d (g y) (b y)) := by
  unfold windowPart
  rw [P.eval_swap,Q.eval_swap,← eval_sub]
  exact eval_congr _ fun _ _ => column_part _ _ _ _ _ _ _ _ _

end Mott.Spatial
