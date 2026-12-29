module

public import Sweep.FilmSpin

/-! # Both finite volume observables on the canonical sample -/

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

variable [DecidableEq τ]
open Spray Sweep.Chain

variable {q : ℝ} {V Q b l₀ κ : ℕ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)


def low (R : ℝ) (a : Scene τ L K n m d) :=
  partialMass R a.book.floorSite a.book.floorStep (active a)

def energy (i : Axis) (a : Scene τ L K n m d) :=
  kernelEnergy (circuit a) (uniformPins _ hp hu) (active a) (a.book.floorStep i)

theorem low_eq (R : ℝ) :
    (law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs n).eval (low R) =
      MeshLaw.lowMesh T E L K n ρ R := by
  rw [MeshLaw.lowMesh,dite_eq_left ⟨hk,hs,hl,hw,hp,hu⟩]
  exact sample_law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs
    (n := n) (fun B π c => partialMass R B.floorSite B.floorStep (kept (smallCircuit B π) c))

theorem energy_eq (i : Axis) :
    (law hr hw hp hu (E.book T.blocks.calendar) hk hl hs n).eval (energy hp hu i) =
      MeshLaw.markedMesh T E hs hk hl n hr hw hp hu i true := by
  exact sample_law hr hw hp hu (E.book T.blocks.calendar) hk hl hs (n := n)
    (fun B π c => kernelEnergy (smallCircuit B π) (uniformPins _ hp hu)
      (kept (smallCircuit B π) c) (B.floorStep i))

end Mott.Scene
