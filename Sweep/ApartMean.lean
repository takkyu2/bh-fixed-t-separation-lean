module

public import Sweep.ApartBags

/-! # A product rule for grand means of local functions in disconnected regions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

variable {B : Finset Ω} (h : Disjoint (F.graph.near D) E)
include h

theorem apart_sum (f : Finset Ω → ℝ) :
    ∑ Z ∈ F.bags (D ∪ E), f Z =
      ∑ X ∈ F.bags D, ∑ Y ∈ F.bags E, f (X ∪ Y) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun u _ => u.1 ∪ u.2)
    (fun _ hu => F.apart_union h (mem_product.mp hu).1 (mem_product.mp hu).2)
    ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    obtain ⟨ha₁,ha₂⟩ := F.apart_recover h (mem_product.mp ha).1 (mem_product.mp ha).2
    obtain ⟨hb₁,hb₂⟩ := F.apart_recover h (mem_product.mp hb).1 (mem_product.mp hb).2
    rw [he] at ha₁ ha₂
    exact Prod.ext (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)
  intro Z hz
  have hh := (F.mem_bags.mp hz).2
  have hb (T : Finset V) : Z ∩ F.objects T ∈ F.bags T :=
    F.mem_bags.mpr ⟨inter_subset_right,fun a ha b hb => hh _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1⟩
  refine ⟨(Z ∩ F.objects D,Z ∩ F.objects E),mem_product.mpr ⟨hb _,hb _⟩,?_⟩
  ext z
  simp only [mem_union,mem_inter]
  exact ⟨fun ha => ha.elim And.left And.left,fun ha => (F.classify h ((F.mem_bags.mp hz).1 ha)).imp
    (fun hx => ⟨ha,hx⟩) (fun hx => ⟨ha,hx⟩)⟩

theorem apart_mass {f g : Finset Ω → ℝ} (hf : F.Local T f) (hg : F.Local S g)
    (ht : T ⊆ D) (hs : S ⊆ E) (w : Ω → ℝ) :
    F.massOn w (D ∪ E) (fun Z => f Z * g Z) = F.massOn w D f * F.massOn w E g := by
  unfold massOn
  rw [F.apart_sum h,sum_mul]
  refine sum_congr rfl fun X hx => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have hu := (F.mem_bags.mp hx).1
  have hv := (F.mem_bags.mp hy).1
  have hd := F.apart_sets h
  have he : f (X ∪ Y) = f X := by
    refine hf.2 _ _ ?_
    rintro p ⟨x,hat,hp⟩
    rw [mem_union]
    exact or_iff_left fun ha => disjoint_left.mp hd (ht hat) ((F.mem_objects.mp (hv ha)).1 hp)
  have he' : g (X ∪ Y) = g Y := by
    refine hg.2 _ _ ?_
    rintro p ⟨x,hat,hp⟩
    rw [mem_union]
    exact or_iff_right fun ha => disjoint_left.mp hd ((F.mem_objects.mp (hu ha)).1 hp) (hs hat)
  simp only [prod_union ((F.apart_objects h).mono hu hv),he,he']
  ring

theorem apart_mean {f g : Finset Ω → ℝ} (hf : F.Local T f) (hg : F.Local S g)
    (ht : T ⊆ D) (hs : S ⊆ E) (w : Ω → ℝ) :
    F.localMean w (D ∪ E) (fun Z => f Z * g Z) = F.localMean w D f * F.localMean w E g := by
  have hp := F.apart_mass h (F.local_one D) (F.local_one E) (Subset.refl _) (Subset.refl _) w
  simp only [mul_one,massOn_const] at hp
  rw [localMean,localMean,localMean,hp,F.apart_mass h hf hg ht hs,div_mul_div_comm]

end Mott.Catalogue

