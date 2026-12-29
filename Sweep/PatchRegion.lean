module

public import Sweep.PatchWeight

/-! # Transport of connected supports and exclusions in a subregion -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Patch
set_option synthInstance.maxSize 512

variable {V W Ω Ξ : Type} [DecidableEq V] [DecidableEq W]
    {G : Vicinity V} {H : Vicinity W} {e : V ↪ W} {D A B : Finset V}

def Region (G : Vicinity V) (H : Vicinity W) (e : V ↪ W) (D : Finset V) :=
  ∀ x ∈ D, ∀ y ∈ D, e y ∈ H.hood (e x) ↔ y ∈ G.hood x

namespace Region
variable (h : Region G H e D)
include h

theorem connected (hA : A ⊆ D) : H.Connected (A.map e) ↔ G.Connected A := by
  constructor
  · intro ht
    refine ⟨(Finset.map_nonempty).mp ht.1,fun x hx B hb h₀ y hy => ?_⟩
    have hs : H.Sealed (A.map e) ((A ∩ B).map e) := by
      intro u hu v hv he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b,hb',rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨ha,ha'⟩ := mem_inter.mp ha
      exact (Finset.mem_map' e).mpr (mem_inter.mpr ⟨hb',hb a ha' b hb' ((h _ (hA ha) _ (hA hb')).mp he)⟩)
    have hx' := ht.2 (e x) ((Finset.mem_map' e).mpr hx) _ hs (by
      intro z _ hz
      rw [mem_singleton.mp hz]
      exact (Finset.mem_map' e).mpr (mem_inter.mpr ⟨hx,h₀ x hx (mem_singleton_self _)⟩))
    exact (mem_inter.mp ((Finset.mem_map' e).mp (hx' ((Finset.mem_map' e).mpr hy)))).2
  intro ht
  refine ⟨Finset.map_nonempty.mpr ht.1,fun u hu B hb h₀ v hv => ?_⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
  have hs : G.Sealed A (A.filter fun z => e z ∈ B) := by
    intro a ha b hb' he
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb',hb (e a) ha' (e b) ((Finset.mem_map' e).mpr hb')
      ((h _ (hA ha) _ (hA hb')).mpr he)⟩
  exact (mem_filter.mp (ht.2 x hx _ hs (by
    intro z hz he
    rw [mem_singleton.mp he]
    exact mem_filter.mpr ⟨hx,h₀ _ ((Finset.mem_map' e).mpr hx) (mem_singleton_self _)⟩) hy)).2

theorem exclude (hA : A ⊆ D) (hB : B ⊆ D) :
    Disjoint (H.near (A.map e)) (B.map e) ↔ Disjoint (G.near A) B := by
  rw [disjoint_left,disjoint_left]
  constructor
  · intro ht y hy hb
    obtain ⟨x,hx,hxy⟩ := G.mem_near.mp hy
    exact ht (H.mem_near.mpr ⟨e x,(Finset.mem_map' e).mpr hx,(h _ (hA hx) _ (hB hb)).mpr hxy⟩)
      ((Finset.mem_map' e).mpr hb)
  intro ht z hz hb
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨u,hu,huy⟩ := H.mem_near.mp hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
  exact ht (G.mem_near.mpr ⟨x,hx,(h _ (hA hx) _ (hB hy)).mp huy⟩) hy

theorem cylinder (m : ℕ) :
    Region (G.cylinder m) (H.cylinder m) (cell e m) (sheet m D) := by
  rintro ⟨j,x⟩ hx ⟨k,y⟩ hy
  have hh := h x (mem_product.mp hx).2 y (mem_product.mp hy).2
  simp [Vicinity.cylinder,hh]

end Region
end Mott.Patch

