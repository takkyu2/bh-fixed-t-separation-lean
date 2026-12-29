module

public import Sweep.Held
public import Sweep.Fuel
public import Winding.Section
public import Mott.Gauge

/-! # A winding circuit forces a large district even with unswapped excursions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Book
set_option synthInstance.maxSize 512


open Sweep Short
open scoped Fin.CommRing
variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
  {s : Port p n m} {x y : Site L} {t : Stamp n m} {i : B.Mark}
  {π : Reel p n m} {c : Toss B.Mark}


open Wind

theorem ends_adjacent (hx : B.Ends i x) (hy : B.Ends i y) :
    y ∈ (cubicGraph L).hood x := by
  have he : (B.path i).y ∈ (cubicGraph L).hood (B.path i).x :=
    cubicGraph_edge i.val.2.1
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (cubicGraph _).self _
  · exact he
  · exact (cubicGraph _).flip he
  exact (cubicGraph _).self _

variable [NeZero L] [Fintype τ] [NeZero p]

theorem stays_near (ha : B.Aligned π) {a : Fin p}
    (hx : home B.chart a ∈ B.district c x) (t : Stamp n m) :
    B.chart.site (markPort (B.contacts.replace c π) t a) ∈
      (cubicGraph L).near (B.district c x) := by
  have hh := B.held ha hx t
  by_cases hf : B.Free t (B.chart.site (markPort (B.contacts.replace c π) t a))
  · exact (cubicGraph L).subset_near _ (hh.1 hf)
  unfold Free at hf
  push Not at hf
  obtain ⟨i,hi,ht⟩ := hf
  obtain ⟨hu,hv⟩ := hh.2 i hi ht
  exact (cubicGraph L).mem_near.mpr
    ⟨_,hv,B.ends_adjacent (B.input_iff.mp hu).2 hi⟩

theorem loop_near (ha : B.Aligned π) (c : Toss B.Mark)
    {A : Finset (Port p n m)} (hA : A ∈ loops (dial (B.contacts.replace c π))) :
    ∃ x, ∀ s ∈ A, B.chart.site s ∈ (cubicGraph L).near (B.district c x) := by
  let ρ := B.contacts.replace c π
  obtain ⟨a,rfl⟩ := has_root hA
  refine ⟨home B.chart (past ρ a),?_⟩
  rintro ⟨t,b⟩ hb
  obtain ⟨b,rfl⟩ := (offsetPerm ρ t).surjective b
  have he := mem_loop.mp hb
  change (dial ρ).SameCycle a (markPort ρ t b) at he
  rw [same_past,mark_past] at he
  exact B.stays_near ha (B.orbit_held ha (mem_filter.mpr ⟨mem_univ _,he⟩)) t

end Mott.Book

namespace Mott.Short
open Wind
variable {L K n m p : ℕ} {z : Film (Site L) K n m} {hp : p ≤ K}
  (D : Chart hp z) {π : Reel p n m} {A : Finset (Port p n m)}

def offset (i : Axis) (k : Fin L) (x : Site L) :=
  (liftFrom k (x i):ℝ) - ((x i).val:ℝ)

theorem seam_offset (hl : 3 ≤ L) (i : Axis) (k : Fin L) (x y : Site L)
    (ht : y ∈ (cubicGraph L).hood x) (hx : x i ≠ k) (hy : y i ≠ k) :
    (L:ℝ) * seam i x y = offset i k y - offset i k x := by
  by_cases he : y = x
  · subst y; simp
  obtain ⟨e,h,rfl⟩ := mem_image.mp ((mem_insert.mp ht).resolve_left he)
  obtain ⟨_,rfl⟩ := mem_filter.mp h
  have hh : ((dst e i).val:ℝ) - (src e i).val + L * (across e i:ℝ) = step e i := by
    exact_mod_cast edge_lift e i
  rw [seam_edge hl i e,offset,offset]
  rw [← liftFrom_step e hx hy,Int.cast_sub] at hh
  linarith only [hh]

theorem no_seam (hl : 3 ≤ L) (rz : Routed (cubicGraph L) z)
    (h : D.Follows π) (i : Axis) (ha : A ∈ loops (dial π))
    {R : Finset (Site L)} (hr : ∀ a ∈ A, D.site a ∈ R) (hs : R.card < L) :
    ∑ a ∈ A, filmD hp (seam i) z a = 0 := by
  have hex : ∃ k : Fin L, k ∉ R.image (fun x => x i) := by
    by_contra! he
    have hh : (univ : Finset (Fin L)) ⊆ R.image (fun x => x i) := fun k _ => he k
    have h' := (card_le_card hh).trans card_image_le
    rw [card_univ,Fintype.card_fin] at h'
    omega
  obtain ⟨k,hk⟩ := hex
  have hh (a) (hx : a ∈ A) : D.site a i ≠ k :=
    fun he => hk (mem_image.mpr ⟨_,hr a hx,he⟩)
  let f := fun a => offset i k (D.site a)
  apply mul_left_cancel₀ (show (L:ℝ) ≠ 0 by exact_mod_cast (by omega : L ≠ 0))
  rw [mul_zero]
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl (g := fun a => f (dial π a) - f a) ?_) ?_
  · intro a hx
    have hy := hh _ ((loop_closed ha a).mpr hx)
    unfold f
    rw [h] at hy ⊢
    rw [physical D]
    refine seam_offset hl i k _ _ ?_ (hh _ hx) hy
    obtain ⟨j,hj⟩ := located D a
    rw [hj]; exact rz _ _ _ j
  rw [sum_sub_distrib,loop_sum ha f,sub_self]

end Mott.Short
