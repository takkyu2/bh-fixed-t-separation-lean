module

public import Sweep.TangentReplace

/-! # Currents and energy densities in centered coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}


structure Canvas (L : ℕ) where
  X : Type
  finite : Fintype X
  K : Matrix X X ℝ
  s : X → Site L
  q : Axis → X → ℝ
  V : X → ℝ
  F : Site L → ℝ
  o : Site L

attribute [instance] Canvas.finite

namespace Canvas
variable (A : Canvas L)

def sound := Markov A.K ∧ Cubic A.K A.s A.q ∧ ∀ i x, |A.q i x| ≤ 1
def line (i : Axis) (u : Site L) := collectAt A.s (A.q i) (A.o+u)
def flow (T : ℝ) (i : Axis) (u : Site L) :=
  mixedFlux A.s A.q (fun x => huber T (A.V x)) i (A.o+u)
def correction (T : ℝ) (i : Axis) (u : Site L) :=
  negativeFlux A.s A.q (fun x => huber T (A.V x)) i (A.o+u)
def localCost (T : ℝ) (u : Site L) := clippedCost A.K A.s T A.V (A.o+u)
def defect (u : Site L) := imbalance A.K A.s A.V (A.o+u)
def height (u : Site L) := offsetsL1 A.s A.V 0 (A.o+u)
def spread (u : Site L) := offsetsL1 A.s A.V (A.F u) (A.o+u)
def carrier (T : ℝ) (u : Site L) := huber T (A.F u)

theorem jumps (hl : 3 ≤ L) (ha : A.sound) (ht : 0 ≤ T) (u : Site L) :
    A.localCost T u ≤ incoming (A.flow T) u + 2*T*A.defect u := by
  refine (clipped_bound hl ha.1 ha.2.1 ht A.V (A.o+u)).trans_eq ?_
  have he (i : Axis) : behind (A.o+u) i = A.o + behind u i := by
    rw [add_comm,retire_first,add_comm]
  simp only [incoming,flow,defect,he]

theorem change (ha : A.sound) (ht : 0 ≤ T) (i : Axis) (u : Site L) :
    |A.flow T i u - A.line i u * A.carrier T u -
      (A.correction T i (ahead u i) - A.correction T i u)| ≤ 2*T * A.spread u := by
  unfold flow line carrier correction spread
  rw [← advance_add]
  exact mixed_cost A.s i (ha.2.2 i) ht A.V _ _

end Canvas

end Mott.Spatial
