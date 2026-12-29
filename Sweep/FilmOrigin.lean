module

public import Sweep.FilmMean

/-! # Rooting the complete finite sample at a uniform spatial point -/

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


abbrev Root (τ : Type) (L K n m d : ℕ) [NeZero K] [NeZero L] [Fintype τ] :=
  Site L × Scene τ L K n m d

def record (a : Root τ L K n m d) :=
  a.2.book.recordAt hd a.1 a.2.seed

def rooted (n : ℕ) : Weighted (Root τ L K n m d) :=
  (unif (Site L)).paired (law hr hw hp hu cal hk hl hs n)

include U in
theorem rooted_total (n : ℕ) :
    (rooted hr hw hp hu cal hk hl hs n).total = 1 :=
  Weighted.paired_total _ (unif_total _) (law_total hr hw hp hu cal hk hl hs U n)

theorem rooted_eval (f : Root τ L K n m d → ℝ) :
    (rooted hr hw hp hu cal hk hl hs n).eval f =
      (law hr hw hp hu cal hk hl hs n).eval (fun a => (∑ u, f (u,a)) / ((L^3:ℕ):ℝ)) := by
  rw [rooted,Weighted.paired_eval,Weighted.eval_swap]
  simp only [unif_eval,site_card]

include U in
theorem rooted_read (f : Spatial.Survey R K n m → ℝ) :
    (rooted hr hw hp hu cal hk hl hs n).eval (fun a => f (record hd a)) =
      listen hr hw hd hk cal f := by
  rw [rooted,Weighted.paired_eval]
  refine Eq.trans ?_ ((unif (Site L)).const_eval (unif_total _) _)
  refine Weighted.eval_congr _ fun u _ => ?_
  rw [← watch_mean U hr hw hd hk cal f u,← marginal hr hw hp hu cal hk hl hs]
  refine Weighted.eval_congr _ fun a ha => ?_
  have he := follows hr hw hp hu cal hk hl hs ha
  simp only [record,Book.recordAt,watch,observe,Book.bag,he]

end Mott.Scene
