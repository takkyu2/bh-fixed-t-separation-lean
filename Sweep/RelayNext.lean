module

public import Sweep.RelaySkip

/-! # Matching the two successors of an internal live vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]

variable {P : Finset X} {P' : Finset Y} {l : ℕ}


theorem Boards.other (h : Boards D E c d p q n R)
    (ha : Wind.Resolvent.mesh (E.run d) P' = B')
    (hb : Alike p k R B B') (e : R x y) (hx : p x < k)
    (hz : x ∈ B) (f : R (D.run (complement D B c) x) w)
    (hc : Wind.Resolvent.mesh (D.run c) P = B) :
    w = E.run d y ∨ w = E.run (complement E B' d) y := by
  obtain ⟨u,hu⟩ := (h.may e f).mp ⟨_,rfl⟩
  have hw := (hb f ((h.left _ x).1.trans hx)).mp
    ((complement_closed D h.built hc x).mpr hz)
  subst w
  exact step_choice E h.built' ha u ((hb e hx.le).mp hz) hw

theorem Boards.alternate (h : Boards D E c d p q n R)
    (ha : Wind.Resolvent.mesh (D.run c) P = B)
    (ha' : Wind.Resolvent.mesh (E.run d) P' = B')
    (hb : Alike p k R B B') (hk : k ≤ n) (e : R x y) (hx : p x < k)
    (hz : x ∈ B) :
    R (D.run (complement D B c) x) (E.run (complement E B' d) y) := by
  have hy := (h.height e).symm.trans_lt hx
  obtain ⟨w,hw⟩ := h.here _ ((h.left (complement D B c) x).1.trans (hx.trans_le hk))
  obtain ⟨z,hz'⟩ := h.there _ ((h.right (complement E B' d) y).1.trans (hy.trans_le hk))
  rcases h.other ha' hb e hx hz hw ha with a | a
  · rcases h.flip.other ha (h.alike hb) e hy ((hb e hx.le).mp hz) hz' ha' with b | b
    · exact (show z = D.run (complement D B c) x from
        b.trans ((h.step e hw).mpr a.symm)) ▸ hz'
    exact b ▸ hz'
  exact a ▸ hw

end Mott.Spatial
