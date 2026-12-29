module

public import Sweep.FilmEnergy

/-! # Measuring the zero mode and the renewal energy on a common canonical sample -/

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




def net (i : Axis) (x : Scene τ L K n m d) : ℝ :=
  flow (x.book.floorStep i) (active x)

theorem net_eq (i : Axis) :
    (law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs n).eval
      (fun x => (net i x)^2) = MeshLaw.measureMesh T E L K n ρ i none := by
  rw [MeshLaw.measureMesh,dite_eq_left ⟨hs,hk,hl,hw,hp,hu⟩]
  exact sample_law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs (n:=n)
    (fun B π c => flow (B.floorStep i) (kept (smallCircuit B π) c)^2)

theorem renew_eq (i : Axis) :
    (law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs n).eval (energy hp hu i) =
      MeshLaw.measureMesh T E L K n ρ i (some true) := by
  rw [MeshLaw.measureMesh,dite_eq_left ⟨hs,hk,hl,hw,hp,hu⟩]
  exact energy_eq T.mesh.pos.le hw hp hu hk hl hs T E i

end Mott.Scene
