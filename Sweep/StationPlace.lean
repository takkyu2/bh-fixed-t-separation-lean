module

public import Sweep.StationRisk

/-! # Auxiliary cuts indexed by the entire set of top-level boxes -/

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

def eligible (ℓ : Layout H) (A : Point → Prop) (X : Point) :=
  (tiles (ℓ.b^ℓ.n) X).filter (ℓ.useful A)

def fieldPins (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (X : Point) :=
  univ.biUnion fun j => (B₀.atlas j).pins (eligible ℓ (A₀ j) X)

def orbitStation (B₀ B₁ : Stack ι (Fin m) p N M H) (e : Perm (Port p N M)) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (X : Point) :=
  B₀.fieldPins ℓ A₀ X ∪ (B₁.fieldPins ℓ A₀ X).image e.symm

def indexOf (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (z : Port p N M) :=
  parent (ℓ.b^ℓ.n) ((B₀.atlas (B₀.tag z.2)).box z)

omit [Fintype ι] [NeZero m] in
theorem field_onCuts (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (X : Point) : OnCuts (B₀.fieldPins ℓ A₀ X) := by
  intro z hz
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
  exact cutoff z hj

omit [Fintype ι] [NeZero m] in
theorem field_in (hu : U ⊆ eligible ℓ (A₀ j) X) :
    (B₀.atlas j).pins U ⊆ B₀.fieldPins ℓ A₀ X :=
  (pin_mono hu).trans (subset_biUnion_of_mem
    (fun k => (B₀.atlas k).pins (eligible ℓ (A₀ k) X)) (mem_univ j))

omit [Fintype ι] [NeZero m] in
theorem field_index (hs : ∀ j x, ℓ.useful (A₀ j) x → (B₀.atlas j).OpenSound ℓ.B x)
    (hz : z ∈ B₀.fieldPins ℓ A₀ X) : B₀.indexOf ℓ z = X := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
  obtain ⟨⟨i,y⟩,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp (mem_product.mp hy).2
  obtain ⟨ht,ha⟩ := mem_filter.mp hu
  have hh := ((hs j u ha).label hv i).2.2
  change parent (ℓ.b^ℓ.n) ((B₀.atlas (B₀.tag (B₀.name j y))).box
    ((B₀.atlas j).mark i y)) = X
  rw [B₀.assign,hh]
  exact (mem_tiles (pow_pos ℓ.base_pos _)).mp ht

omit [Fintype ι] [NeZero m] in
theorem station_seed (ht : m ≤ ℓ.b^ℓ.n)
    (hc : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀))
    (hx : X ∈ tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o) (j : Fin m) :
    ∃ U, Seed ℓ (A₀ j) U ∧ U ⊆ eligible ℓ (A₀ j) X := by
  have hu : spine ℓ.b ℓ.d ℓ.o (ready ℓ.b (A₀ j)) ℓ.n X := by
    apply chain_project ℓ.base_pos
    rw [Nat.div_eq_of_lt (j.isLt.trans_le ht)]
    exact hc.chain ℓ.base_pos ht le_rfl ℓ.height hx
  let G := ready ℓ.b (A₀ j)
  have hg : Layered ℓ.b ℓ.d G :=
    fun _ _ _ h => (one_hole h).trans (by decide)
  obtain ⟨U,hU,he,hv,ha⟩ := (hg.spine ℓ.base_pos ℓ.o).binary ℓ.scale.wide ℓ.height hu
  have hs : Seed ℓ (A₀ j) U := ⟨hU,he,fun x hy => spine_zero.mp (ha x hy)⟩
  exact ⟨U,hs,fun y hy => mem_filter.mpr ⟨hv hy,hs.good y hy⟩⟩

variable (h : Duplex B₀ B₁ e ℓ A₀ C S ε P)
include h

theorem Duplex.any_station (ht : m ≤ ℓ.b^ℓ.n)
    (hc : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀))
    (hx : X ∈ tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o) :
    Station B₀ B₁ e ℓ A₀ (orbitStation B₀ B₁ e ℓ A₀ X) := by
  refine ⟨union_cuts (field_onCuts _ _ _ _) ((h.inside 0).symm.cuts (field_onCuts _ _ _ _)),?_⟩
  intro j
  obtain ⟨U,hu,ha⟩ := station_seed ht hc hx j
  refine ⟨U,hu,(field_in ha).trans subset_union_left,fun z hz => ?_⟩
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem e.symm (field_in ha hz)),by simp⟩

omit [NeZero m] in
theorem Duplex.locate (hz : z ∈ orbitStation B₀ B₁ e ℓ A₀ X) :
    B₀.indexOf ℓ z = X ∨ B₁.indexOf ℓ (e z) = X := by
  rcases mem_union.mp hz with h₀ | h₁
  · exact .inl (field_index (fun j => (h.front j).sound) h₀)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h₁
  rw [apply_symm_apply]
  exact .inr (field_index (fun j => (h.rear j).sound) hv)

end Stack
end Atlas
end Mott
