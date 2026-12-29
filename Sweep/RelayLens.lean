module

public import Sweep.RelayRoot

/-! # Transport of a bond shift, a loop average and a diagonal return at one offset -/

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

variable {L M : ℕ} {s : X → Site L} {t : Y → Site M}
  {u o : Site L} {v a : Site M} {g : Axis → X → ℝ} {j : Axis → Y → ℝ}


structure Lens (D : Switches ι X) (E : Switches κ Y) (c : Toss ι) (d : Toss κ)
    (s : X → Site L) (t : Y → Site M) (g : Axis → X → ℝ) (j : Axis → Y → ℝ)
    (u o : Site L) (v a : Site M) (n : ℕ) (R : X → Y → Prop)
    : Prop extends Boards D E c d (distAt s u) (distAt t v) n R where
  same : ∀ ⦃x y⦄, R x y → probe (u+o) (s x) = probe (v+a) (t y)
  value : ∀ ⦃x y⦄, R x y → ∀ i, g i x = j i y

theorem Lens.shift (h : Lens D E c d s t g j u o v a n R) (hn : 1 ≤ n) (i : Axis) :
    shiftFields s g (D.run c) i o u = shiftFields t j (E.run d) i a v := by
  unfold shiftFields rootField
  refine h.pair.sum h.fibre h.toRelay.flip.fibre (fun x hx y _ e => ?_)
  have hx' : distAt s u x = 0 := distAt_zero.mpr (mem_filter.mp hx).2
  simp only [atBase,h.value e i]
  split
  · rw [h.same (h.next e (by omega))]
  rw [h.same e]

theorem Lens.ring (h : Lens D E c d s t g j u o v a n R) (hk : k ≤ n)
    (ha : Alike (distAt s u) l R A A') (ht : ∀ x ∈ A, #(loop (D.run c) x) ≤ k) (i : Axis) :
    ringFields s g (D.run c) A i o u = ringFields t j (E.run d) A' i a v := by
  unfold ringFields ringField
  refine h.root ha fun x y e hx => ?_
  have hx' := distAt_zero.mpr hx
  unfold ringWeight
  exact h.onLoop e (by omega) (ht x x.property) (fun z w r =>
    congrArg₂ (· * ·) (h.value r i) (h.same r))

theorem Lens.hit (h : Lens D E c d s t g j u o v a n R)
    (ha : Wind.Resolvent.mesh (D.run c) P = B)
    (ha' : Wind.Resolvent.mesh (E.run d) P' = B')
    (hb : Alike (distAt s u) k R B B') (hk : k ≤ n) (i : Axis) (r : ℝ) :
    returnFields D r s g B c k i o u = returnFields E r t j B' d k i a v := by
  unfold returnFields hitField
  refine h.root hb fun x y e hx => ?_
  unfold hitWeight
  have hh := h.equalRows ha ha' hb hk
  refine hh.reading (h.pair.sub B B') ?_ (show SubPair R B B' x y from e) ?_ _
  · intro z w e
    exact congrArg₂ (· * ·) (h.same e) (h.value e i)
  · simp [distAt_zero.mpr hx]

end Mott.Spatial
