module

public import Sweep.RoadDeal

/-! # The slots retained after erasing waits agree on both books -/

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

variable [Fintype τ]


omit [NeZero p] in
theorem row_iff : s ∈ Resolvent.row p n m ↔ s.1 = (0,0) := by
  obtain ⟨t,a⟩ := s
  refine ⟨fun h => ?_,fun h => mem_image.mpr ⟨a,mem_univ _,Prod.ext h.symm rfl⟩⟩
  obtain ⟨i,_,he⟩ := mem_image.mp h
  exact congrArg Prod.fst he.symm

theorem Sends.active (h : B.Sends C u l S ξ η) (hp : Pairing S)
    (e : B.Coupled C S s w) (hx : separation u (B.chart.site s) ≤ l)
    (ha : s ∈ activeFilm B) : w ∈ activeFilm C := by
  simp only [activeFilm,mem_union,row_iff,movers,mem_filter,mem_univ,true_and] at ha ⊢
  rcases ha with (h₁ | h₁) | h₁
  · exact .inl (.inl (e.1.symm.trans h₁))
  · exact .inl (.inr (mt (hp (h.out e hx).1 e.2.1).mpr h₁))
  obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
  obtain ⟨j,_,he⟩ := h.gates i (.inr hx)
  exact .inr (mem_image.mpr ⟨j,mem_univ _,(B.port_pair C hp he e).mp rfl⟩)

theorem Road.active (h : B.Road C u v' l S ξ η)
    (e : B.Coupled C S s w) (hx : separation u (B.chart.site s) ≤ l) :
    s ∈ activeFilm B ↔ w ∈ activeFilm C :=
  ⟨h.forward.active h.sites e hx,
    h.reverse.active h.sites.flip e.rev ((h.dist e.2.1).symm.trans_le hx)⟩

theorem book_wait (hπ : B.chart.Follows π) (ha : Arc (dial π) (activeFilm B) s v) :
    B.chart.site (dial π v) = B.chart.dest s := by
  induction ha with
  | start => exact hπ _
  | pass _ hn ih => rw [hπ,off_movie B hn,ih]

end Mott.Book
