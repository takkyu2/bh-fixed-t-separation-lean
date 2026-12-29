module

public import Sweep.SliceStop

/-! # The exact observation process in an arbitrary cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

open Patch
variable {R : ℕ} (hd : width R ≤ L)



open Spatial.Bands Catalogue
variable {f : Spatial.Survey R K n m → ℝ} {b q : ℕ}
set_option exponentiation.threshold 200000


theorem process (g : (Site L → Spatial.Survey R K n m) → ℝ) :
    (law hr hw hp hu cal hk hl hs n).eval (fun x => g (fun y => record hd (y,x))) =
      (bondLaw L K n m hr hw).eval (fun z =>
        (unif (Book.Noise L K n m)).eval (fun ξ =>
          g (fun y => survey (pointAt hd y) hk cal (pieces (cubicGraph L) z) ξ))) := by
  let G := fun z : Film (Site L) K n m × Book.Noise L K n m =>
    g (fun y => survey (pointAt hd y) hk cal (pieces (cubicGraph L) z.1) z.2)
  refine Eq.trans ?_ ((marginal hr hw hp hu cal hk hl hs G).trans ?_)
  · refine Weighted.eval_congr _ fun a ha => ?_
    have he := follows hr hw hp hu cal hk hl hs ha
    simp only [G,record,Book.recordAt,Book.bag,he]
  rw [audience,Weighted.paired_eval]

theorem window_variance (f : Spatial.Survey R K n m → ℝ) (b : ℕ) (u : Site L) (c : ℝ)
    (H : Dilute (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)))
    {μ : ℝ} (hμ : |μ| ≤ 1/8) (U : MeshSize s r w m) :
    (law hr hw hp hu cal hk hl hs n).eval (fun x =>
      smooth b (fun y => f (record hd (y,x))-c) u ^ 2) =
    ((filled H μ).paired (unif (Book.Noise L K n m))).eval (fun z =>
      smooth b (fun y => observe hd hk cal f y z-c) u ^ 2) := by
  let P := U.law hl (hμ.trans (by norm_num)) n
  have he := process hr hw hp hu cal hk hl hs hd (fun F => smooth b (fun y => f (F y) - c) u ^ 2)
  rw [he,Weighted.paired_eval,← bond_filled P H hr hw]
  rfl

end Mott.Scene
