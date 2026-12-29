module

public import Sweep.ProjectionPair

/-! # Averaging the projected increment over a cube of starting points -/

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

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


def seen (W : Weighted (Spatial.Survey R K n m)) (G : Root τ L K n m d → Prop)
    (hd : width R ≤ L) (F : Root τ L K n m d → ℝ) (u : Site L) :=
  W.eval fun z => |(P.partLaw G hd z).eval fun x => F (slid u x)|

omit [DecidableEq τ] in
theorem seen_dom (h : Panel (P.root n) (record hd) G W)
    (F : Root τ L K n m d → ℝ) (u : Site L) :
    P.seen W G hd F u ≤ (P.root n).eval (fun x => |F x|) :=
  (h.project_abs (fun x => F (slid u x))).trans_eq (P.slide_eval (fun x => |F x|) u)

omit [DecidableEq τ] in
theorem seen_sub (F J : Root τ L K n m d → ℝ) (u : Site L) :
    P.seen W G hd F u ≤ P.seen W G hd (fun x => F x - J x) u + P.seen W G hd J u := by
  rw [seen,seen,seen,← eval_add]
  refine W.eval_mono fun z _ => ?_
  rw [eval_sub]
  refine le_trans ?_ (abs_add_le _ _)
  rw [sub_add_cancel]

omit [DecidableEq τ] in
theorem seen_block (F : Root τ L K n m d → ℝ) (b : ℕ) [NeZero b] (u : Site L)
    (hh : ∀ y : Site b, P.seen W G hd F (u+Spatial.offset L y) ≤ δ) :
    P.seen W G hd (block b F) u ≤ δ := by
  refine le_trans ?_ ((unif (Site b)).eval_upper (unif_total _) (fun y _ => hh y))
  unfold seen block Spatial.smooth
  rw [eval_swap (unif (Site b)) W]
  refine W.eval_mono fun z _ => ?_
  rw [eval_swap]
  simp only [slid,add_assoc]
  exact abs_eval _ _

omit [DecidableEq τ] in
theorem seen_block_dom (h : Panel (P.root n) (record hd) G W)
    (F : Root τ L K n m d → ℝ) (b : ℕ) [NeZero b] (u : Site L) :
    P.seen W G hd (block b F) u ≤ (P.root n).eval (fun x => |F x|) :=
  P.seen_block F b u (fun _ => P.seen_dom h F _)

end Mott.Scene.Trial
