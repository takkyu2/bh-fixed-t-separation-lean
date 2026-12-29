module

public import Sweep.RoadSite

/-! # A matching of physical inputs propagates through one routing event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  {B : Book τ L K n m p d} {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} {C : Book τ M K n m p' d}
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}

open Spatial
variable [NeZero p] [NeZero p'] {u : Site L} {v' : Site M}
  {S : Site L → Site M → Prop} {l r : ℕ}


omit [NeZero p] [NeZero p'] in
theorem Coupled.rev (h : B.Coupled C S s w) : C.Coupled B (Flip S) w s :=
  ⟨h.1.symm,h.2.1,h.2.2.symm⟩

theorem Road.rev (h : B.Road C u v' l S ξ η) : C.Road B v' u l (Flip S) η ξ :=
  ⟨h.sites.flip,fun _ _ r => (h.dist r).symm,h.reverse,h.forward⟩

theorem Sends.keySubset (h : B.Sends C u l S ξ η) (hs : Pairing S)
    {y : Site M} (e : S x y) (hx : separation u x < l) (t : Stamp n m) :
    B.keys t x ⊆ C.keys t y := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := B.mem_keys.mp hb
  have hu : separation u (B.chart.site (t,a)) ≤ l := by
    rw [← ha] at hx
    exact (cubic_sep u (B.follows_edge (t,a))).1.trans hx
  obtain ⟨⟨w,j⟩,hw⟩ := h.ports (t,a) hu
  have ht : t = w := hw.1
  subst w
  obtain ⟨hd,hb⟩ := h.out hw hu
  exact C.mem_keys.mpr ⟨j,(hs hd e).mp ha,hb.symm⟩

theorem Road.next (h : B.Road C u v' l S ξ η) (e : B.Coupled C S s w)
    (hx : separation u (B.chart.site s) + 2 ≤ l) :
    B.Coupled C S (dial (B.rollReel ξ) s) (dial (C.rollReel η) w) := by
  obtain ⟨hd,hk⟩ := h.forward.out e (by omega)
  have ht := (cubic_sep u (B.follows_edge s)).2
  have hv : separation u (B.chart.dest s) < l := by omega
  have he := h.dist hd
  refine ⟨congrArg (tick n m) e.1,?_,
    B.linked_rank C (h.forward.seeds hd hv.le) e.1 ?_ hk⟩
  · rw [B.roll_follows,C.roll_follows]
    exact hd
  rw [e.1]
  exact subset_antisymm (h.forward.keySubset h.sites hd hv _)
    (h.reverse.keySubset h.sites.flip hd (he.symm.trans_lt hv) _)

end Mott.Book
