module

public import Sweep.PatchCube

/-! # Every level between a support and its exterior neighborhood must occur -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {L P R K n m : ℕ} {x y : Site L} {a b : Site P} {r : ℝ}

theorem crossed_levels {V : Type} [DecidableEq V] {G : Vicinity V} {A : Finset V} {a b : V}
    (f : V → ℕ) (hf : ∀ x y, y ∈ G.hood x → f y ≤ f x+1)
    (hc : G.Connected A) (ha : a ∈ A) (hb : b ∈ G.near A) :
    f b ≤ f a + A.card := by
  have hs : Ico (f a) (f b) ⊆ A.image f := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    by_contra hn
    have hm (x : V) (hx : x ∈ A) : f x ≠ j := fun e => hn (mem_image.mpr ⟨x,hx,e⟩)
    let U := A.filter fun x => f x < j
    have he : G.Sealed A U := by
      intro x hx y hy hxy
      have := hf _ _ hxy
      have ht := (mem_filter.mp hx).2
      have hy' := hm _ hy
      exact mem_filter.mpr ⟨hy,by omega⟩
    have hh : A ⊆ U := hc.2 a ha U he (fun x hx he => by
      rw [mem_singleton.mp he]
      exact mem_filter.mpr ⟨ha,lt_of_le_of_ne hl (hm _ ha)⟩)
    obtain ⟨x,hx,hy⟩ := G.mem_near.mp hb
    have := hf x b hy
    have ht := (mem_filter.mp (hh hx)).2
    omega
  have he := (card_le_card hs).trans card_image_le
  rw [Nat.card_Ico] at he
  omega

def radius (x : Site L) (c : Cell (Site L) m) : ℝ := separation x c.2

theorem cylinder_step (x : Site L) (a b : Cell (Site L) m)
    (h : b ∈ ((cubicGraph L).cylinder m).hood a) :
    separation x b.2 ≤ separation x a.2 + 1 := by
  rcases mem_insert.mp h with rfl|h
  · exact Nat.le_succ _
  rcases mem_insert.mp h with rfl|h
  · exact Nat.le_succ _
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  exact (cubic_sep x hy).2

theorem radial [NeZero K] (x : Site L) :
    (catalog (cubicGraph L) K n m).Profile (radius x) := by
  intro p hp a ha b hb
  have hc := ((catalog (cubicGraph L) K n m).mem_objects.mp hp).2
  have he : separation x b.2 ≤ separation x a.2 + (support p).card :=
    crossed_levels (fun z => separation x z.2) (cylinder_step x) hc ha hb
  change (separation x b.2 : ℝ) ≤ (separation x a.2 : ℝ) + ((support p).card:ℝ)
  exact_mod_cast he

theorem cover_cells [NeZero L] (hL : width R ≤ L) (x : Site L)
    (a : Cell (Site L) m) (ha : radius x a ≤ R) :
    a ∈ (sheet m (core (width R))).map (cell (locate (centred hL x)) m) := by
  have he : separation x a.2 ≤ R := Nat.cast_le.mp ha
  have hm := centred_cover hL he
  rw [← locate_window] at hm
  obtain ⟨p,hp,hp'⟩ := Finset.mem_map.mp hm
  exact Finset.mem_map.mpr ⟨(a.1,p),mem_product.mpr ⟨mem_univ _,hp⟩,Prod.ext rfl hp'⟩

end Mott.Patch

