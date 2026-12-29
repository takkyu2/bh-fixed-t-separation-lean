module

public import Sweep.CutPhysical

/-! # Uniform marking on the physical jumps, contacts and one time slice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h ε : ℝ}
variable [NeZero K] (B : Book τ L K n m p d)
variable [NeZero L] [NeZero p] [Fintype τ] [DecidableEq τ]

def assignment (he : 0 < ε) (hu : ε ≤ 1/2) (i : Axis) (π : Reel p n m) :=
  (#(activeFilm B) * ε + 1) *
    (4 * flow (disp B i) univ ^ 2 + 3 *
      cutCost (B.contacts.circuit (B.straight π)) L (B.contacts.built _)
        (active_contacts B _) he hu (disp B i))

def filmGeometry (he : 0 < ε) (hu : ε ≤ 1/2) (i : Axis) :=
  (spool B.slots B.z).eval (assignment B he hu i)

theorem film_geometry (he : 0 < ε) (hu : ε ≤ 1/2) (i : Axis) :
    (L:ℝ)^2 * (spool B.slots B.z).eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π)) ≤ filmGeometry B he hu i := by
  rw [← B.align_law,← Weighted.eval_mul,filmGeometry,← Weighted.positive_eval,
    ← Weighted.positive_eval _ (assignment B he hu i)]
  refine Weighted.eval_mono _ fun π hπ => ?_
  have hf := (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)).follows
  have ha := cut_power (B.contacts.circuit (B.straight π)) (B.contacts.built _)
    (active_contacts B _) he hu (by have := B.large; omega)
    (disp_lifted B hf i) (off_coordinate B hf i) (off_disp B i)
  refine le_trans (le_of_eq ?_) ha
  rw [← Weighted.eval_mul]
  exact Weighted.eval_congr _ fun c _ => by
    rw [Contacts.circuit_run,self_disp B (B.contacts.change_follows _ hf)]

end Mott.Wind.Resolvent
