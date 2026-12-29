module

public import Sweep.TimeGap

/-! # One spacetime component pays for every separated window it meets -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


variable {X Y : Finset (Site L)} {l u : Fin (m+1)} {x y : Site L}
  {b f : Fin (k+1)} {z : Film (Site L) K n m}
  {r w h s : ℝ} {R : ℕ} {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {J : ι → Fin (k+1)}


namespace Weeks
variable {E : Weeks k l₀ m} {A : Finset (Cell (Site L) m)}

def Split (R : ℕ) (I : Finset ι) (W : ι → Finset (Site L)) (J : ι → Fin (k+1)) :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → far R (W i) (W j) ∨ Cylinder.Gap (k+1) (J i).val (J j).val

def spread (E : Weeks k l₀ m) (R : ℕ) (b : Fin (k+1)) (X : Finset (Site L))
    (f : Fin (k+1)) (Y : Finset (Site L)) :=
  ∀ x ∈ X, ∀ l, E.slot b l → ∀ y ∈ Y, ∀ u, E.slot f u → 2*R ≤ gap (l,x) (u,y)

def aura (E : Weeks k l₀ m) (A : Finset (Cell (Site L) m)) (R : ℕ) (b : Fin (k+1))
    (X : Finset (Site L)) :=
  A.filter fun c => ∃ x ∈ X, ∃ l, E.slot b l ∧ gap (l,x) c < R

theorem Split.spread (h : Split R I W J) (hr : 2*R ≤ l₀+1)
    {i j} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    E.spread R (J i) (W i) (J j) (W j) := by
  intro x hx l hl y hy u hu
  rcases h _ hi _ hj hn with hs|hs
  · exact (hs _ hx _ hy).trans (le_max_left _ _)
  exact (wide_gap hr hs hl hu).trans (le_max_right _ _)

theorem spread.disjoint (h : E.spread R b X f Y) (A : Finset (Cell (Site L) m)) :
    Disjoint (E.aura A R b X) (E.aura A R f Y) := by
  refine disjoint_left.mpr fun c hc hd => ?_
  obtain ⟨x,hx,l,hl,he⟩ := (mem_filter.mp hc).2
  obtain ⟨y,hy,u,hu,hf⟩ := (mem_filter.mp hd).2
  have hh := h _ hx _ hl _ hy _ hu
  have hs := gap_triangle (l,x) c (u,y)
  omega

theorem spread.card (h : E.spread R b X f Y)
    (ha : ((cubicGraph L).cylinder m).Connected A)
    (hx : ∃ x ∈ X, ∃ l, E.slot b l ∧ (l,x) ∈ A)
    (hy : ∃ y ∈ Y, ∃ u, E.slot f u ∧ (u,y) ∈ A) :
    R ≤ (E.aura A R b X).card := by
  obtain ⟨x,hx,l,hl,hj⟩ := hx
  obtain ⟨y,hy,u,hu,hk⟩ := hy
  have he : range R ⊆ (E.aura A R b X).image (gap (l,x)) := by
    intro r hr
    have hh := h _ hx _ hl _ hy _ hu
    have ht := mem_range.mp hr
    obtain ⟨c,hc,hv⟩ := level ha hj hk (R := r) (by omega)
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,x,hx,l,hl,by rw [hv]; exact ht⟩,hv⟩
  simpa only [card_range] using (card_le_card he).trans card_image_le

open Catalogue

theorem Split.budget {A : Finset (Cell (Site L) m)}
    (h : Split R I W J) (hw : 2*R ≤ l₀+1) (ha : ((cubicGraph L).cylinder m).Connected A)
    (f : ι → Prop) (hf : ∀ i ∈ I, f i → ∃ x ∈ W i, ∃ j, E.slot (J i) j ∧ (j,x) ∈ A)
    (hs : 0 ≤ s) (hr : s ≤ R) :
    s * ∑ i ∈ I, flag (f i) ≤ s + A.card := by
  classical
  let T := I.filter f
  have he : ∑ i ∈ I, flag (f i) = T.card := by
    unfold flag; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  by_cases hh : T.card ≤ 1
  · have ht : (T.card:ℝ) ≤ 1 := by exact_mod_cast hh
    exact (mul_le_of_le_one_right hs ht).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hd : ∀ i ∈ T, R ≤ (E.aura A R (J i) (W i)).card := by
    intro i hi
    obtain ⟨j,hj,hne⟩ := exists_mem_ne (s := T) (by omega) i
    obtain ⟨hi,fi⟩ := mem_filter.mp hi
    obtain ⟨hj,fj⟩ := mem_filter.mp hj
    exact (h.spread (E := E) hw hi hj hne.symm).card ha (hf i hi fi) (hf j hj fj)
  have hc : R*T.card ≤ A.card := by
    have hsub : T.biUnion (fun i => E.aura A R (J i) (W i)) ⊆ A := by
      intro c hc
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
      exact (mem_filter.mp hi).1
    have hg := card_le_card hsub
    rw [card_biUnion (fun i hi j hj hne =>
      (h.spread (E := E) hw (mem_filter.mp hi).1 (mem_filter.mp hj).1 hne).disjoint A)] at hg
    simpa [Nat.mul_comm] using (sum_le_sum hd).trans hg
  exact ((mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) T.card)).trans
    (by exact_mod_cast hc : (R:ℝ)*T.card ≤ A.card)).trans (le_add_of_nonneg_left hs)


end Weeks
end Mott
