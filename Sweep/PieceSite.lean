module

public import Sweep.PiecePeak
public import Sweep.Crowd

/-! # Local control by at most one active spacetime piece per layer and site -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512


variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
open Short Wind Wind.Resolvent Sweep.Chain


def attachedAt (x : Site L) := B.bag.filter fun u => x ∈ Short.space u

theorem attached_bound (x : Site L) : #(B.attachedAt x) ≤ m+1 := by
  let A := B.attachedAt x
  have hh (i : A) : ∃ j, (j,x) ∈ support i.val :=
    mem_space.mp (mem_filter.mp i.property).2
  choose f hf using hh
  have hi : Function.Injective f := by
    intro i j he
    refine Subtype.ext (unique_piece B.routed (mem_filter.mp i.property).1
      (mem_filter.mp j.property).1 (hf i) ?_)
    rw [he]; exact hf j
  simpa [A] using Fintype.card_le_of_injective f hi

def departures (x : Site L) := (movers B).filter fun a => B.chart.site a = x

theorem departure_count (x : Site L) :
    #(B.departures x) ≤ (m+1) * peak (cubicGraph L) B.z := by
  have hs : (B.departures x).image (code B.chart) ⊆ (B.attachedAt x).biUnion schedule := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    have ht := (mem_filter.mp ha).2
    obtain ⟨k,hk⟩ := Short.located B.chart a
    have h := (hop_active (show (B.z a.1.1 a.1.2 (B.chart.site a)).2 k ≠ B.chart.site a by
      rwa [← hk])).1
    rw [← cover_pieces B.routed] at h
    obtain ⟨u,hu,hh⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,
      mem_space.mpr ⟨_,by rw [← hx]; exact hh⟩⟩,code_in B.chart _ ht ?_⟩
    have he := congrArg (fun q => atTime q a.1 (B.chart.site a))
      ((mem_pieces B.routed).mp hu).2.2.2
    exact (splice_in hh a.1.2).symm.trans he
  rw [← card_image_of_injective _ (code_inj B.chart)]
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (B.attached_bound x)))
  intro u hu
  rw [schedule_card]
  exact (moving_burden u).trans (burden_peak (mem_filter.mp hu).1)

theorem row_site_bound (x : Site L) :
    #((row p n m).filter fun a => B.chart.site a = x) ≤ peak (cubicGraph L) B.z := by
  refine le_trans ?_ (initial_peak B.routed x)
  have he : initial B.z = (B.chart.profile (0,0)).val := B.chart.source (0,0)
  rw [he]
  change _ ≤ number (B.chart.profile (0,0)) x
  rw [← Marked.seats_count]
  refine (card_le_card (t := (Marked.seatsAt (B.chart.profile (0,0)) x).image (sectionAt (0,0))) ?_).trans card_image_le
  intro a ha
  obtain ⟨ha,hx⟩ := mem_filter.mp ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩,rfl⟩

end Mott.Book
