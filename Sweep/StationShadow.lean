module

public import Sweep.StationPlace

/-! # Avoiding all discarded cycles that touch any one top-level box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable [Fintype ι] [NeZero m] {Q : Finset (Port p N M)}
  {D : ℕ}

def visits (f : Perm (Port p N M)) (z : Port p N M) :=
  univ.filter fun y => y.1.2 = 0 ∧ f.SameCycle y z

def Brief (f : Perm (Port p N M)) (T : Finset (Port p N M)) (D : ℕ) :=
  ∀ z, ¬ Live f T z → (visits f z).card ≤ D

def testBox (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (Z : Point) :=
  univ.biUnion fun j => (B₀.atlas j).pins (tiles (ℓ.b^ℓ.n) Z)

def boxCost (ℓ : Layout H) (m M : ℕ) := m * ((M+1)*H^3*(ℓ.b^ℓ.n)^3)

omit [Fintype ι] [NeZero m] in
theorem testBox_count (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (Z : Point) :
    (B₀.testBox ℓ Z).card ≤ boxCost ℓ m M := by
  unfold testBox
  refine card_biUnion_le.trans ((sum_le_sum (fun j _ =>
    (B₀.atlas j).pins_size (tiles (ℓ.b^ℓ.n) Z))).trans_eq ?_)
  rw [sum_const,tiles_card,card_univ,Fintype.card_fin,smul_eq_mul,boxCost]

omit [Fintype ι] [NeZero m] in
theorem testBox_in (B₀ : Stack ι (Fin m) p N M H) (j : Fin m) (i : Fin (M+1))
    (hx : parent H x ∈ tiles (ℓ.b^ℓ.n) Z) :
    (B₀.atlas j).mark i x ∈ B₀.testBox ℓ Z :=
  mem_biUnion.mpr ⟨j,mem_univ _,mem_pins hx ℓ.width⟩

def roomy (ℓ : Layout H) (m M D : ℕ) :=
  2*(boxCost ℓ m M * D) < (ℓ.b^(ℓ.d-ℓ.n))^3

variable (h : Duplex B₀ B₁ e ℓ A₀ C S ε P)
include h

theorem Duplex.clear_station (ht : m ≤ ℓ.b^ℓ.n)
    (hc : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀)) (hd : roomy ℓ m M D)
    (hf : Brief (B₀.machine.run c) T D) (Z : Point) :
    ∃ X ∈ tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o, ∀ z ∈ B₀.testBox ℓ Z,
      Live (B₀.machine.run c) (orbitStation B₀ B₁ e ℓ A₀ X) z → Live (B₀.machine.run c) T z := by
  let f := B₀.machine.run c
  let V := (B₀.testBox ℓ Z).filter fun z => ¬Live f T z
  let R := V.biUnion (visits f)
  have hs : R.card ≤ boxCost ℓ m M * D :=
    (card_biUnion_le_card_mul _ _ _ fun z hz => hf z (mem_filter.mp hz).2).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (testBox_count _ _ _)))
  let W := R.image (B₀.indexOf ℓ) ∪ R.image (fun u => B₁.indexOf ℓ (e u))
  have hw : W.card ≤ 2*(boxCost ℓ m M * D) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hs) (card_image_le.trans hs))
  have hu : ¬tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o ⊆ W := by
    intro hall
    have hh := (card_le_card hall).trans hw
    rw [tiles_card] at hh
    exact Nat.not_lt.mpr hh hd
  obtain ⟨X,hx,hn⟩ := not_subset.mp hu
  refine ⟨X,hx,?_⟩
  rintro z hz ⟨u,hu,he⟩
  by_contra ha
  have hr : u ∈ R := mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,ha⟩,
    mem_filter.mpr ⟨mem_univ _,(h.any_station ht hc hx).1 u hu,he⟩⟩
  rcases h.locate hu with ha'|ha'
  · exact hn (mem_union_left _ (mem_image.mpr ⟨u,hr,ha'⟩))
  exact hn (mem_union_right _ (mem_image.mpr ⟨u,hr,ha'⟩))

end Stack
end Atlas
end Mott
