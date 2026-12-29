module

public import Sweep.Tether

/-! # Nearest physical slots are transported without a tie-breaking convention -/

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


namespace Tether
variable (h : Tether hl hm s t o a j H)
include h
omit [Fintype X] [Fintype Y]

theorem near_eq (e : H x y) (hr : 3*j ≤ R)
    (hu : separation 0 u ≤ j) (hx : distAt s o x ≤ j) :
    separation (o+u) (s x) = separation (a+mirror hl hm u) (t y) := by
  have hv : separation 0 (s x-o) ≤ j := (off_distance _ _).trans_le hx
  rw [h.coords e,distance_plus,mirror_distance hl hm hv hu hr,
    ← distance_plus u (s x-o) o,add_sub_cancel]

theorem near (e : H x y) (hr : 3*j ≤ R)
    (hu : separation 0 u + separation (o+u) (s x) ≤ j) (hx : nearest s (o+u) x) :
    nearest t (a+mirror hl hm u) y := by
  have he : separation o (o+u) = separation 0 u := by
    simpa only [add_zero] using distance_plus 0 u o
  have hf : separation a (a+mirror hl hm u) = separation 0 u := by
    simpa only [add_zero,mirror_length hl hm (x:=u) (by omega)] using
      distance_plus 0 (mirror hl hm u) a
  have h₁ : separation 0 u ≤ j := by omega
  have h₂ : distAt s o x ≤ j :=
    (sep_triangle _ (o+u) _).trans (by rw [he]; exact hu)
  intro z
  rw [← h.near_eq e hr h₁ h₂]
  by_contra! hz
  have ht : distAt t a z ≤ j :=
    (sep_triangle _ (a+mirror hl hm u) _).trans (by rw [hf]; omega)
  obtain ⟨p,hp⟩ := h.there z ht
  rw [← h.near_eq hp hr h₁ ((h.distance hp).trans_le ht)] at hz
  exact (hx p).not_gt hz

end Tether

end Mott.Spatial
