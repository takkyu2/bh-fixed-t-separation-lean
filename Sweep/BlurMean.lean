module

public import Sweep.BlurBlock

/-! # Spatial averaging contracts second and fourth moments on the rooted law -/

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

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}


omit [DecidableEq τ] in
theorem block_mean (f : Root τ L K n m d → ℝ) :
    (P.root n).eval (block b f) = (P.root n).eval f := by
  unfold block Spatial.smooth
  rw [Weighted.eval_swap]
  refine Eq.trans ?_ ((unif (Site b)).const_eval (unif_total _) _)
  exact Weighted.eval_congr _ fun u _ => P.shifted f (Spatial.offset L u)

omit [DecidableEq τ] in
theorem block_sq (f : Root τ L K n m d → ℝ) :
    (P.root n).eval (fun x => block b f x ^ 2) ≤ (P.root n).eval (fun x => f x ^ 2) := by
  refine le_trans ((P.root n).eval_mono ?_) (P.block_mean (b:=b) (fun x => f x ^ 2)).le
  intro x _
  exact (unif (Site b)).square_mean (unif_total _) (fun u => f (x.1+Spatial.offset L u,x.2))

omit [DecidableEq τ] in
theorem broad_sq (f : Root τ L K n m d → ℝ) :
    (P.root n).eval (fun x => broad b f x ^ 2) ≤ (P.root n).eval (fun x => f x ^ 2) :=
  (P.block_sq _).trans ((P.block_sq _).trans (P.block_sq _))

omit [DecidableEq τ] in
theorem block_four (f : Root τ L K n m d → ℝ) :
    (P.root n).eval (fun x => block b f x ^ 4) ≤ (P.root n).eval (fun x => f x ^ 4) := by
  simp only [show 4 = 2*2 by decide,pow_mul]
  refine le_trans ((P.root n).eval_mono ?_) (P.block_sq (b:=b) (fun x => f x ^ 2))
  intro x _
  exact pow_le_pow_left₀ (sq_nonneg _) ((unif (Site b)).square_mean
    (unif_total _) (fun u => f (x.1+Spatial.offset L u,x.2))) _

omit [DecidableEq τ] in
theorem broad_four (f : Root τ L K n m d → ℝ) :
    (P.root n).eval (fun x => broad b f x ^ 4) ≤ (P.root n).eval (fun x => f x ^ 4) :=
  (P.block_four _).trans ((P.block_four _).trans (P.block_four _))

end Mott.Scene.Trial
