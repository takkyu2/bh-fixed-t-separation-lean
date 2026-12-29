module

public import Sweep.MarginSigned

/-! # Sampling an observation law conditional on a finite input -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {X Y : Type} [DecidableEq Y] (P : Weighted X) (G : X → Weighted Y)


def emptyLaw (Y : Type) : Weighted Y where
  dom := ∅
  w _ := 0
  nonneg _ _ := le_rfl

def pick := (P.joint G).push Prod.snd

theorem pick_eval (f : Y → ℝ) :
    (P.pick G).eval f = P.eval (fun x => (G x).eval f) := by
  rw [pick,push_eval,joint_eval]

theorem pick_total (ht : P.total = 1) (hg : ∀ x ∈ P.dom, (G x).total = 1) :
    (P.pick G).total = 1 := by
  rw [pick,push_total,joint_total _ hg,ht]

theorem pick_mem {y : Y} (hy : y ∈ (P.pick G).dom) : ∃ x ∈ P.dom, y ∈ (G x).dom := by
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hy
  exact ⟨x,P.mem_joint.mp hx⟩

end Mott.Weighted
