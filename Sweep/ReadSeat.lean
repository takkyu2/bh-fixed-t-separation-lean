module

public import Sweep.RoadLens
public import Sweep.CubeCompare
public import Sweep.TagTransport

/-! # A local reconstruction of every labeled column from the film gas -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}


def SeatIn (r : Row (Site L) K) (k : ℕ) (y : Site L) :=
  ∃ hk : k < r.1.val, r.2 ⟨k,hk⟩ = y

def Column (z : Film (Site L) K n m) (t : Stamp n m) (x : Site L) (k : ℕ) (y : Site L) :=
  SeatIn (atTime z t x) k y

def Seated (A : FilmBag L K n m) (t : Stamp n m) (x : Site L) (k : ℕ) (y : Site L) :=
  (∃ z ∈ A, (t.1,x) ∈ support z ∧ Column z t x k y) ∨
  (¬(∃ z ∈ A, (t.1,x) ∈ support z) ∧ k = 0 ∧ y = x)

theorem seated_congr (he : ∀ z, (t.1,x) ∈ support z → (z ∈ A ↔ z ∈ A')) :
    Seated A t x k y ↔ Seated A' t x k y := by
  unfold Seated
  have hs (z) (P : Prop) :
      (z ∈ A ∧ (t.1,x) ∈ support z ∧ P) ↔ (z ∈ A' ∧ (t.1,x) ∈ support z ∧ P) := by
    by_cases hx : (t.1,x) ∈ support z
    · rw [he z hx]
    simp [hx]
  refine or_congr (exists_congr fun z => hs z _) (and_congr_left' (not_congr ?_))
  exact exists_congr fun z => by simpa using hs z True

theorem col_part {z f : Film (Site L) K n m} (hr : Routed (cubicGraph L) z)
    (hf : f ∈ pieces (cubicGraph L) z) (hx : (t.1,x) ∈ support f) :
    Column f t x k y ↔ Column z t x k y := by
  have hu := ((mem_pieces hr).mp hf).2.2.2
  have he : atTime z t x = atTime f t x := by
    have hh := congrArg (fun g => atTime g t x) hu
    simpa only [atTime,restrictTo,splice_in hx] using hh
  rw [Column,Column,he]

theorem seated_pieces {z : Film (Site L) K n m} (hr : Routed (cubicGraph L) z) :
    Seated (pieces (cubicGraph L) z) t x k y ↔ Column z t x k y := by
  have he : (∃ f ∈ pieces (cubicGraph L) z, (t.1,x) ∈ support f) ↔
      (t.1,x) ∈ support z := by rw [← mem_biUnion,cover_pieces hr]
  by_cases hx : (t.1,x) ∈ support z
  · rw [Seated,he,iff_true_intro hx]
    simp only [not_true_eq_false,false_and,or_false]
    obtain ⟨f,hf,hu⟩ := he.mpr hx
    exact ⟨by rintro ⟨g,hg,hv,hw⟩; exact (col_part hr hg hv).mp hw,
      fun h => ⟨f,hf,hu,(col_part hr hf hu).mpr h⟩⟩
  have hz := mt he.mp hx
  have hh : ¬∃ f ∈ pieces (cubicGraph L) z, (t.1,x) ∈ support f ∧ Column f t x k y := by
    rintro ⟨f,hf,hu,_⟩; exact hz ⟨f,hf,hu⟩
  rw [Seated,or_iff_right hh,and_iff_right hz,Column,atTime,vacant_row hx]
  simp [SeatIn,idle,eq_comm]

end Mott.Spatial
