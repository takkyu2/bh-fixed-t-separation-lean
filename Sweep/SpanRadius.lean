module

public import Sweep.SpanRisk

/-! # The least available communication radius on regular samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable {u t D : ℕ}


omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem space_for (hu : u ≤ P.A.t) : width (u+1) ≤ L :=
  (Wide.span_width P.hi.five hu).trans (P.hi.room_for (by decide))

theorem link_exists (x : Root τ L K n m d) (hx : P.regular x.2) :
    ∃ u, 1 ≤ u ∧ P.linked u x :=
  ⟨P.A.t,P.hi.one,P.linked_of_regular P.hi.boxes (P.space_for le_rfl) x hx⟩

def radius (x : Root τ L K n m d) :=
  if hx : P.regular x.2 then Nat.find (P.link_exists x hx) else 0

theorem radius_spec (x : Root τ L K n m d) (hx : P.regular x.2) :
    1 ≤ P.radius x ∧ P.linked (P.radius x) x := by
  rw [radius,dite_eq_left hx]
  exact Nat.find_spec (P.link_exists x hx)

theorem radius_min (x : Root τ L K n m d) (hu : 1 ≤ u) (hx : P.linked u x) :
    P.radius x ≤ u := by
  rw [radius]
  split
  · exact Nat.find_min' _ ⟨hu,hx⟩
  exact Nat.zero_le _

theorem radius_le (x : Root τ L K n m d) : P.radius x ≤ P.A.t := by
  by_cases he : P.regular x.2
  · exact P.radius_min x P.hi.one (P.linked_of_regular P.hi.boxes (P.space_for le_rfl) x he)
  simp [radius,he]

omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem trial_room (h : Wide a C m w D j) (ht : j ≤ P.A.t) : j^D ≤ L :=
  (Nat.pow_le_pow_left (ht.trans P.level) D).trans
    (h.small L (ht.trans (by simpa using P.hi.room_for (i:=1) (by decide))))

end Mott.Scene.Trial
