module

public import Sweep.ViewerFields

/-! # Fibrewise bounds under the common conditional law -/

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

variable (hr : j+t^8000+5 ≤ R) (hx : l₀ ∈ A.pairs.dom)


def via (f : Site M → Root τ M K n m d → ℝ) (u : Site L) (z : SampleAt τ L K n m d R) :=
  B.read (f (mirror A.hd B.hd u)) z.1

theorem via_bound {f : Site M → Root τ M K n m d → ℝ}
    (hf : ∀ y, 0 ≤ f (mirror A.hd B.hd u) y) :
    A.pairs.eval (A.via B f u) ≤ (Q.root n).eval (f (mirror A.hd B.hd u)) :=
  A.dominated B hf

include hr hx

theorem one_size (hu : separation 0 u ≤ j) (i : Axis) :
    (B.samples l₀.1).eval (fun y =>
      offsetsL1 (P.site l₀.2.2) (P.bring Q A.hd B.hd j t l₀.2 i y)
        (Q.rise n i (mirror A.hd B.hd u) y) (l₀.2.1+u)) ≤
      A.via B (Q.sizeBill n i) u l₀ :=
  eval_mono _ fun _ hy => (A.comparable B hr hx hy).size hu i

theorem one_height (hu : separation 0 u ≤ j) (i : Axis) :
    (B.samples l₀.1).eval (fun y => P.slotSum l₀.2
      (fun z => |P.bring Q A.hd B.hd j t l₀.2 i y z|) u) ≤
      A.via B (Q.originBill n i) u l₀ :=
  eval_mono _ fun _ hy => (A.comparable B hr hx hy).height hu i

theorem size (hu : separation 0 u ≤ j) (i : Axis) :
    (A.diffView B i l₀).spread u ≤
      A.via A (P.sizeBill n i) u l₀ + A.via B (Q.sizeBill n i) u l₀ :=
  (column_gap (A.samples l₀.1) (B.samples l₀.1) (P.site l₀.2.2) (l₀.2.1+u)
    (P.bring P A.hd A.hd j t l₀.2 i) (P.bring Q A.hd B.hd j t l₀.2 i)
    (P.rise n i (mirror A.hd A.hd u)) (Q.rise n i (mirror A.hd B.hd u))).trans
    (add_le_add (A.one_size A hr hx hu i) (A.one_size B hr hx hu i))

theorem height (hu : separation 0 u ≤ j) (i : Axis) :
    (A.diffView B i l₀).height u ≤
      A.via A (P.originBill n i) u l₀ + A.via B (Q.originBill n i) u l₀ :=
  (column_height (A.samples l₀.1) (B.samples l₀.1) (P.site l₀.2.2) (l₀.2.1+u)
    (P.bring P A.hd A.hd j t l₀.2 i) (P.bring Q A.hd B.hd j t l₀.2 i)).trans
    (add_le_add (A.one_height A hr hx hu i) (A.one_height B hr hx hu i))

end Mott.Scene.Trial.Viewer
