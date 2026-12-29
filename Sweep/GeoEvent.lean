module

public import Sweep.GeoInner

/-! # The product of the internal and external tests under independent percolation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}

def fringe (A : S → Finset S) (f : ℕ → S) (n : ℕ) (u : S) :=
  (contacts A f n u).image (wire f u)

def starAt (A : S → Finset S) (f : ℕ → S) (n : ℕ) (u : S) :=
  star (contacts A f n u) (wire f u)

theorem separate {v : S} (hu : u ∉ track f n) (hne : u ≠ v) :
    Disjoint (fringe A f n u) (fringe A f n v) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,he⟩ := mem_image.mp he'
  have hm : u ∈ wire f v j := by rw [he]; simp [wire]
  simp only [wire,mem_insert,mem_singleton] at hm
  exact hu (in_track.mpr ⟨j,(in_contacts.mp hj).1,(hm.resolve_left hne).symm⟩)

theorem clean (hu : u ∉ track f n) :
    Disjoint (track f n).powerset (fringe A f n u) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp he'
  exact hu (mem_powerset.mp he (by simp [wire]))

variable [Fintype S]

def remote (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :=
  ∏ u ∈ (track f n)ᶜ, starAt A f n u C

def envelope (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :=
  skeleton A f n C * remote A f n C

theorem envelope_pos (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :
    0 ≤ envelope A f n C := mul_nonneg (skeleton_nonneg _ _ _ _)
  (prod_nonneg fun _ _ => star_nonneg _ _ _)

theorem remote_local (A : S → Finset S) (f : ℕ → S) (n : ℕ) :
    Reads (track f n).powersetᶜ (remote A f n) := by
  intro C D he
  refine prod_congr rfl fun u hu => star_local _ _ C D ?_
  intro e h
  exact he _ (mem_compl.mpr fun hy => disjoint_left.mp
    (clean (A := A) (mem_compl.mp hu)) hy h)

theorem remote_avg (h : Route A f n) :
    avg coin univ (remote A f n) = ∏ u ∈ (track f n)ᶜ, externalCost A f n u := by
  unfold remote
  rw [Bits.product _ _ _ (fringe A f n) (starAt A f n)
    (fun u _ => star_local _ _) (fun _ hu _ _ he => separate (mem_compl.mp hu) he)]
  exact prod_congr rfl fun u _ =>
    star_avg (wire_inj h u (fun _ hi => (in_contacts.mp hi).1))

theorem cost (hA : Network A) (h : Route A f n) :
    avg coin univ (envelope A f n) ≤ tariff A f n := by
  unfold envelope
  rw [independent _ _ (skeleton_local A f n) (remote_local A f n) disjoint_compl_right,
    skeleton_avg h,remote_avg h]
  exact priced hA h

end Sweep.Geo
