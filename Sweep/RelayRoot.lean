module

public import Sweep.RelayJet

/-! # Aggregating corresponding observations at the central spatial fiber -/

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

variable {L M : ℕ} [NeZero L] [NeZero M] {s : X → Site L} {t : Y → Site M}
  {u o : Site L} {v a : Site M} {g : Axis → X → ℝ} {j : Axis → Y → ℝ}


def distAt {L : ℕ} (s : X → Site L) (u : Site L) (x : X) := separation u (s x)

omit [NeZero L] [Fintype X] in
@[simp] theorem distAt_zero : distAt s u x = 0 ↔ s x = u := sep_zero_iff.trans eq_comm

omit [NeZero L] [NeZero M] [Fintype X] [Fintype Y] in
theorem Relay.center (h : Relay D E c d (distAt s u) (distAt t v) n R) (e : R x y) :
    s x = u ↔ t y = v := by rw [← distAt_zero,h.height e,distAt_zero]

omit [NeZero L] [NeZero M] in
theorem Relay.fibre (h : Relay D E c d (distAt s u) (distAt t v) n R) :
    FullOn R (univ.filter fun x => s x = u) (univ.filter fun y => t y = v) := by
  intro x hx
  have hr := (mem_filter.mp hx).2
  obtain ⟨y,e⟩ := h.here _ ((distAt_zero.mpr hr).trans_le (Nat.zero_le _))
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,(h.center e).mp hr⟩,e⟩

omit [NeZero L] [NeZero M] [Fintype X] [Fintype Y] in
theorem Relay.fibreOn (h : Relay D E c d (distAt s u) (distAt t v) n R)
    (ha : Alike (distAt s u) k R A A') :
    FullOn (SubPair R A A') (univ.filter fun x : A => s x = u)
      (univ.filter fun y : A' => t y = v) := by
  intro x hx
  have hr := (mem_filter.mp hx).2
  have he := distAt_zero.mpr hr
  obtain ⟨y,e⟩ := h.here _ (he.trans_le (Nat.zero_le _))
  exact ⟨⟨y,(ha e (he.trans_le (Nat.zero_le _))).mp x.property⟩,
    mem_filter.mpr ⟨mem_univ _,(h.center e).mp hr⟩,e⟩

omit [NeZero L] [NeZero M] [Fintype X] [Fintype Y] in
theorem Relay.root (h : Relay D E c d (distAt s u) (distAt t v) n R)
    (ha : Alike (distAt s u) k R A A') {F : A → Site L → ℝ} {G : A' → Site M → ℝ}
    (he : ∀ (x : A) (y : A'), R x y → s x = u → F x (u+o) = G y (v+a)) :
    rootField (Resolvent.place s A) F o u = rootField (Resolvent.place t A') G a v :=
  (h.pair.sub A A').sum (h.fibreOn ha) (h.flip.fibreOn (h.alike ha))
    (fun x hx y _ r => he x y r (mem_filter.mp hx).2)

end Mott.Spatial
