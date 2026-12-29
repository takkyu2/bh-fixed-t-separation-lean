module

public import Sweep.PieceSite

/-! # A uniform spatial density estimate for the compressed physical circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512


variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
open Short Wind Wind.Resolvent Sweep.Chain


variable [NeZero p] [Fintype τ]

theorem right_site_bound (x : Site L) :
    #((univ.image B.right).filter fun a => B.chart.site a = x) ≤
      7 * ((m+1) * peak (cubicGraph L) B.z) := by
  let A := univ.filter fun i : B.Mark => B.chart.site (B.right i) = x
  have hs : (univ.image B.right).filter (fun a => B.chart.site a = x) ⊆ A.image B.right := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [← card_image_of_injective A (show Function.Injective B.left from B.contacts.first)]
  have hl : A.image B.left ⊆ ((cubicGraph L).hood x).biUnion B.departures := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hx := (mem_filter.mp hi).2
    have hh := B.follows_edge (B.left i)
    rw [B.launch_dest i (B.left_time i) (.inl (B.left_site i)),← B.right_site i,hx] at hh
    exact mem_biUnion.mpr ⟨_,(cubicGraph L).flip hh,mem_filter.mpr ⟨left_moves B i,rfl⟩⟩
  exact (card_le_card hl).trans ((card_biUnion_le_card_mul _ _ _
    (fun y _ => B.departure_count y)).trans (Nat.mul_le_mul_right _ (cubicGraph_card _)))

def siteFactor (m : ℕ) := 1+8*(m+1)

theorem active_density :
    Crowded (Wind.Resolvent.place B.chart.site (activeFilm B))
      (siteFactor m * peak (cubicGraph L) B.z) := by
  intro x
  rw [count_site]
  refine le_trans (card_le_card_of_injOn (fun a : activeFilm B => a.val)
    (t := (activeFilm B).filter fun a => B.chart.site a = x)
    (fun a ha => mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩)
    Subtype.val_injective.injOn) ?_
  rw [activeFilm,filter_union,filter_union]
  refine (card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (B.row_site_bound x) (B.departure_count x)))
    (B.right_site_bound x)).trans ?_)
  unfold siteFactor
  exact le_of_eq (by ring)

theorem active_size :
    #(activeFilm B) ≤ (siteFactor m * peak (cubicGraph L) B.z) * L^3 := by
  have h := B.active_density.sum (fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,site_card] at h
  exact_mod_cast h

end Mott.Book
