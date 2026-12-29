module

public import Sweep.Viewer

/-! # Conditional means, domination, and deletion on the template law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Viewer
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {W : Weighted (Spatial.Survey R K n m)}

variable (A : Viewer P W j t) (B : Viewer Q W j t)
  {z : Spatial.Survey R K n m} {l₀ : SampleAt τ L K n m d R} {c e ε δ T : ℝ}


def read (f : Root τ L K n m d → ℝ) (z : Spatial.Survey R K n m) := (A.samples z).eval f

theorem dominated {f : Root τ M K n m d → ℝ} (hf : ∀ y, 0 ≤ f y) :
    A.pairs.eval (fun z => B.read f z.1) ≤ (Q.root n).eval f := by
  rw [A.recover (B.read f)]
  exact B.panel.dominates (fun y _ => hf y)

theorem second {f : Root τ L K n m d → ℝ} (hf : ∀ y, 0 ≤ f y) :
    A.pairs.eval (fun z => f z.2) ≤ (P.root n).eval f := by
  rw [pairs,joint_eval]
  exact A.panel.dominates (fun y _ => hf y)

theorem loses_read {f : Root τ M K n m d → ℝ} (hf : (Q.root n).loses f ε c) :
    A.pairs.loses (fun z => B.read f z.1) ε c :=
  (B.panel.lift hf).first (V:=A.samples) (fun _ hz => A.unit_mass hz)

theorem read_abs (f : Root τ M K n m d → ℝ) :
    A.pairs.eval (fun z => |B.read f z.1|) ≤ (Q.root n).eval (fun y => |f y|) :=
  (eval_mono _ (fun z _ => (B.samples z.1).abs_eval f)).trans (A.dominated B (fun _ => abs_nonneg _))

theorem product_bound {J : SampleAt τ L K n m d R → ℝ} {g f : Root τ M K n m d → ℝ}
    (hr : j+t^8000+5 ≤ R)
    (he : ∀ z ∈ A.pairs.dom, ∀ y, P.companions Q A.hd B.hd j t z.2 y → J z = g y)
    (hf : ∀ y, 0 ≤ f y) :
    A.pairs.eval (fun z => |J z| * B.read f z.1) ≤
      (Q.root n).eval (fun y => |g y| * f y) := by
  refine le_trans (le_of_eq ?_) (A.dominated B fun y => mul_nonneg (abs_nonneg _) (hf y))
  refine eval_congr _ fun z hz => ?_
  rw [read,read,← eval_mul]
  exact eval_congr _ fun y hy => by rw [he z hz y (A.comparable B hr hz hy)]

end Mott.Scene.Trial.Viewer
