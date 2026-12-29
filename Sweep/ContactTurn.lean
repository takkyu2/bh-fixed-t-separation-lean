module

public import Sweep.VisitCalibrate
public import Sweep.VisitJoint
public import Sweep.TicketProbe

/-! # The two possible orientations of contact with disjoint marked arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


variable {P : Finset (Fin p)} {x y : Fin p} {N G : Wiring p → ℝ}
  {q : Tip S p} {u : Occ S p} {i j C k m : ℕ}
open Marks


namespace Ticket

omit [DecidableEq S] in
theorem touch_iff (ha : D.Active u) (i : Fin p) :
    D.Touch u i ↔ i = slotAt u D.left D.lo ∨ i = slotAt u D.right D.hi := by
  constructor
  · rintro (h|h)
    · left; rw [← h.1,← h.2,slotAt_self]
    right; rw [← h.1,← h.2,slotAt_self]
  rintro (rfl|rfl)
  · exact .inl ⟨place_slotAt ha.1,slotNo_at ha.1⟩
  exact .inr ⟨place_slotAt ha.2.1,slotNo_at ha.2.1⟩

omit [DecidableEq S] in
theorem watch_iff (ha : D.Active q.1) (P : Finset (Fin p)) (x : Fin p) (n : ℕ) :
    D.watch P {x} n q =
      flag (slotAt q.1 D.left D.lo ∈ start q.2 P n x ∨
        slotAt q.1 D.right D.hi ∈ start q.2 P n x) := by
  rw [watch,from_one]
  apply congrArg flag
  exact propext (by simp [touch_iff ha,and_or_left,exists_or])

omit [DecidableEq S] in
theorem active_turn (ha : D.Active q.1) :
    FlipAt q.2 (D.act q).2 (slotAt q.1 D.left D.lo) (slotAt q.1 D.right D.hi) := by
  rw [act,op,ite_eq_left ha]
  exact exchange_flip _ _ _

end Ticket

namespace Marks
omit [NeZero p] in
theorem two_orientations {U V : Finset (Fin p)} (hd : Disjoint U V) (u v : Fin p) :
    flag (u ∈ U ∨ v ∈ U) * flag (u ∈ V ∨ v ∈ V) =
      flag (u ∈ U) * flag (v ∈ V) + flag (u ∈ V) * flag (v ∈ U) := by
  by_cases hu : u ∈ U
  · have hn := disjoint_left.mp hd hu
    simp [flag,hu,hn]
  by_cases hv : v ∈ U
  · have hn := disjoint_left.mp hd hv
    simp [flag,hu,hn,hv]
  simp [flag,hu,hv]

def hit (P : Finset (Fin p)) (x : Fin p) (n : ℕ) (f : Wiring p) (z : Fin p) :=
  flag (z ∈ start f P n x)

omit [NeZero p] in
theorem oriented {f g : Wiring p} {v w : Fin p} (ht : Test P x y N G)
    (he : FlipAt f g v w) (n : ℕ) :
    hit P x n f v * hit P y n f w * (N g - N f) =
      hit P x n f v * hit P y n f w * G f := by
  by_cases hx : v ∈ start f P n x
  · by_cases hy : w ∈ start f P n y
    · rw [ht.turn he (has_arc ht.first hx) (has_arc ht.second hy)]
    simp [hit,flag,hy]
  simp [hit,flag,hx]

end Marks

end Mott
