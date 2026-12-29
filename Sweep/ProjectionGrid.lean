module

public import Sweep.ProjectionWalk

/-! # A gradient test for the conditional spatial field -/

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


def north (F : Root τ L K n m d → ℝ) (i : Axis) (x : Root τ L K n m d) :=
  F (slid (ahead 0 i) x) - F x

def imageValue (G : Root τ L K n m d → Prop) (hd : width R ≤ L)
    (F : Root τ L K n m d → ℝ) (u : Site L) (z : Spatial.Survey R K n m) :=
  (P.partLaw G hd z).eval fun x => F (slid u x)

omit [DecidableEq τ] in
theorem north_mean (F : Root τ L K n m d → ℝ) (i : Axis) :
    (P.root n).eval (north F i) = 0 := by
  unfold north
  rw [eval_sub,P.slide_eval,sub_self]

omit [DecidableEq τ] in
theorem north_block (F : Root τ L K n m d → ℝ) (b : ℕ)
    (x : Root τ L K n m d) (i : Axis) :
    block b (north F i) x = north (block b F) i x := by
  unfold north
  rw [block_sub,slide_blocks]

omit [DecidableEq τ] in
theorem variation_north (F : Root τ L K n m d → ℝ) (u : Site L) (i : Axis) :
    W.variation (P.imageValue G hd F) (ahead u i) u =
    P.seen W G hd (north F i) u := by
  refine W.eval_congr fun z _ => ?_
  simp only [imageValue,north,eval_sub,slid]
  rw [show ahead u i = u + ahead 0 i from by rw [← advance_add,add_zero]]
  simp only [add_assoc]

omit [DecidableEq τ] in
theorem distance_image (hd' : 0 ≤ δ) (hj : separation u 0 ≤ j)
    (h : ∀ x i, separation 0 x ≤ j → P.seen W G hd (north F i) x ≤ δ) :
    W.variation (P.imageValue G hd F) u 0 ≤ j*δ := by
  refine W.walk_ahead hd' ?_ hj
  intro x i hx
  rw [P.variation_north]
  exact h _ _ hx

end Mott.Scene.Trial
