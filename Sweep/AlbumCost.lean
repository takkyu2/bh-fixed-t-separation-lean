module

public import Sweep.Album

/-! # Cancellation of a shared current in two normalized conditional means -/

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


theorem column_gap (P : Weighted Ω) (Q : Weighted Ξ)
    (s : X → Site L) (u : Site L) (f : Ω → X → ℝ) (g : Ξ → X → ℝ) (a : Ω → ℝ) (b : Ξ → ℝ) :
    offsetsL1 s (columnMean P f - columnMean Q g) (P.eval a - Q.eval b) u ≤
      P.eval (fun y => offsetsL1 s (f y) (a y) u) +
      Q.eval (fun y => offsetsL1 s (g y) (b y) u) := by
  refine column_bound (f:=fun y x => f y x-a y) (g:=fun y x => g y x-b y) ?_
  intro x
  simp only [columnMean,Pi.sub_apply,eval_sub]
  ring

theorem column_height (P : Weighted Ω) (Q : Weighted Ξ)
    (s : X → Site L) (u : Site L) (f : Ω → X → ℝ) (g : Ξ → X → ℝ) :
    offsetsL1 s (columnMean P f - columnMean Q g) 0 u ≤
      P.eval (fun y => collectAt s (fun x => |f y x|) u) +
      Q.eval (fun y => collectAt s (fun x => |g y x|) u) :=
  column_bound (f:=f) (g:=g) (fun _ => sub_zero _)

theorem column_error (hp : P.total = 1) (hq : Q.total = 1) (K : Matrix X X ℝ)
    (s : X → Site L) (q : X → ℝ) (u : Site L) (f : Ω → X → ℝ) (g : Ξ → X → ℝ) :
    imbalance K s (columnMean P f - columnMean Q g) u ≤
      P.eval (fun y => collectAt s (fun x => |balanceAt K (f y) x-q x|) u) +
      Q.eval (fun y => collectAt s (fun x => |balanceAt K (g y) x-q x|) u) := by
  refine column_bound (f:=fun y x => balanceAt K (f y) x-q x)
    (g:=fun y x => balanceAt K (g y) x-q x) ?_
  intro x
  rw [balance_sub,balance_mean,balance_mean]
  simp only [columnMean,eval_sub,const_eval P hp,const_eval Q hq,sub_sub_sub_cancel_right]

end Mott.Spatial
