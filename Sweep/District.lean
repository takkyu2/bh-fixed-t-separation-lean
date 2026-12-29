module

public import Sweep.ActiveBonds

/-! # Locality of each free step and of the endpoints of every registered excursion -/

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


theorem step_support (h : B.chart.dest s ≠ B.chart.site s) :
    ∃ u ∈ B.bag, (s.1.1,B.chart.site s) ∈ support u ∧ (s.1.1,B.chart.dest s) ∈ support u := by
  obtain ⟨k,hk⟩ := Short.located B.chart s
  rw [hk] at h ⊢
  obtain ⟨h₁,h₂⟩ := hop_active h
  rw [← cover_pieces B.routed] at h₁
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp h₁
  have hs := ((mem_pieces B.routed).mp hu).2.2.1
  exact ⟨u,hu,he,hs _ he _ h₂ ((cubicGraph L).spatial (B.routed _ _ _ k) _)⟩

theorem step_cover (s : Port p n m) (i : B.Mark) :
    B.Covers i s.1.1 (B.chart.dest s) ↔ B.Covers i s.1.1 (B.chart.site s) := by
  by_cases h : B.chart.dest s = B.chart.site s
  · rw [h]
  obtain ⟨u,hu,hs,hd⟩ := B.step_support h
  rw [B.covers_iff,B.covers_iff]
  constructor
  · intro he; rwa [unique_piece B.routed (B.in_bag i) hu he hd]
  intro he; rwa [unique_piece B.routed (B.in_bag i) hu he hs]

variable [NeZero L]

theorem adjacent (i : B.Mark) : (B.path i).y ∈ Geo.hood L (B.path i).x := by
  let e := i.val.2.1
  change dst e ∈ Geo.hood L (src e)
  unfold dst src
  cases he : e.2.2
  · exact Geo.hood_symm _ _ (Geo.east_mem _ _)
  exact Geo.east_mem _ _

variable [Fintype τ]

theorem free_step (hf : B.Free s.1 (B.chart.site s))
    (hg : B.Free (tick n m s.1) (B.chart.dest s))
    (hs : B.chart.site s ∈ B.district c x) : B.chart.dest s ∈ B.district c x := by
  by_cases h : B.chart.dest s = B.chart.site s
  · rwa [h]
  obtain ⟨u,hu,ha,hb⟩ := B.step_support h
  have he : u ∈ B.debris := by
    refine mem_sdiff.mpr ⟨hu,?_⟩
    intro hp
    obtain ⟨i,_,hi⟩ := mem_image.mp (B.pieces_pool.symm ▸ mem_inter.mpr ⟨hu,hp⟩ :
      u ∈ univ.image B.piece)
    subst u
    have ht := (B.covers_iff i).mpr ha
    have hn : s.1 ≠ (B.path i).a := by
      intro he
      apply hg i ((B.covers_iff i).mpr hb).2.2
      rw [he]
      exact ((B.path i).inside_tick _).mpr ⟨le_rfl,B.later i⟩
    have hm : s.1 ≠ (B.path i).b := by
      intro he
      apply hf i ht.2.2
      rw [he]
      exact B.last_inside i
    exact h (by rw [(B.column rfl ht).2]; simp [Trip.sendTo,hn,hm])
  exact Geo.patch_close u he _ hs (mem_space.mpr ⟨_,ha⟩) (mem_space.mpr ⟨_,hb⟩)

theorem joined_active (hi : c i = true) :
    Geo.Joined (Geo.hood L) (B.bonds c) (B.path i).x (B.path i).y := by
  refine ⟨B.adjacent i,mem_image.mpr ⟨B.piece i,(heads_mem B.injective c i).mpr hi,?_⟩⟩
  exact ring_columns B.two B.large i.val.2.1 (B.cal.room _) _

variable [NeZero p]

theorem flip_local (hi : B.Input i s) (hs : B.chart.site s ∈ B.district c x) :
    B.chart.site (B.contacts.flip c s) ∈ B.district c x := by
  rcases hi with rfl|rfl
  · change B.chart.site (B.contacts.flip c (B.contacts.left i)) ∈ _
    rw [Pairs.flip_left]
    split
    · rename_i he
      change B.chart.site (B.right i) ∈ _
      rw [B.right_site]
      rw [B.left_site] at hs
      exact Geo.patch_step hs (B.joined_active he)
    exact hs
  change B.chart.site (B.contacts.flip c (B.contacts.right i)) ∈ _
  rw [Pairs.flip_right]
  split
  · rename_i he
    change B.chart.site (B.left i) ∈ _
    rw [B.left_site]
    rw [B.right_site] at hs
    obtain ⟨ha,hb⟩ := B.joined_active he
    exact Geo.patch_step hs ⟨Geo.hood_symm _ _ ha,by rw [pair_comm]; exact hb⟩
  exact hs

end Mott.Book
