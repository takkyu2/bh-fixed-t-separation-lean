module

public import Sweep.AtlasRange

/-! # Pairing the spatial fibres of two locally matched slot sets -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Sweep.Chain Patch Scene Scene.Trial
open scoped Fin.NatCast
variable {L M R j k b : ℕ} [NeZero L] [NeZero M]
  {hl : width R ≤ L} {hm : width R ≤ M}
  {o u v : Site L} {a w : Site M}
  {X Y : Type} [Fintype X] [Fintype Y] {s : X → Site L} {t : Y → Site M}
  {H : X → Y → Prop} {x z : X} {y p : Y} {K : Matrix X X ℝ} {G : Matrix Y Y ℝ}


structure Tether (hl : width R ≤ L) (hm : width R ≤ M)
    (s : X → Site L) (t : Y → Site M) (o : Site L) (a : Site M) (j : ℕ) (H : X → Y → Prop) :
    Prop where
  pair : Pairing H
  here : ∀ x, distAt s o x ≤ j → ∃ y, H x y
  there : ∀ y, distAt t a y ≤ j → ∃ x, H x y
  matchAt : ∀ ⦃x y⦄, H x y → street hl hm o a (s x) (t y)

namespace Tether
variable (h : Tether hl hm s t o a j H)
include h

section
omit [Fintype X] [Fintype Y]

omit [NeZero L] [NeZero M] in
theorem rev : Tether hm hl t s a o j (Flip H) := by
  refine ⟨h.pair.flip,h.there,h.here,?_⟩
  intro y x e
  rw [← street_flip]; exact h.matchAt e

theorem distance (e : H x y) : distAt s o x = distAt t a y :=
  street_dist (h.matchAt e)

theorem location_eq (e : H x y) (hu : separation 0 u ≤ R) :
    s x = o+u ↔ t y = a+mirror hl hm u :=
  street_pair (h.matchAt e) (mirror_street hl hm o a hu)

theorem coords (e : H x y) : t y = a + mirror hl hm (s x - o) := by
  have he : street hl hm o a (o+(s x-o)) (a+(t y-a)) := by
    rw [add_sub_cancel,add_sub_cancel]; exact h.matchAt e
  rw [mirror_eq he,add_sub_cancel]

end

theorem complete (hu : separation 0 u ≤ j) (hj : j ≤ R) :
    FullOn H (univ.filter fun x => s x = o+u)
      (univ.filter fun y => t y = a+mirror hl hm u) := by
  intro x hx
  have he := (mem_filter.mp hx).2
  have ht : distAt s o x ≤ j := by
    rw [distAt,he]
    simpa only [add_zero] using (distance_plus 0 u o).trans_le hu
  obtain ⟨y,e⟩ := h.here _ ht
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,(h.location_eq e (hu.trans hj)).mp he⟩,e⟩

theorem whole (hu : separation 0 u ≤ j) (hj : j ≤ R) :
    FullOn (Flip H) (univ.filter fun y => t y = a+mirror hl hm u)
      (univ.filter fun x => s x = o+u) := by
  have he := h.rev.complete ((mirror_length hl hm (hu.trans hj)).trans_le hu) hj
  rwa [mirror_back _ _ (hu.trans hj)] at he

end Tether

end Mott.Spatial
