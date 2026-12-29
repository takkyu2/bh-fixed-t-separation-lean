module

public import Sweep.BlockDisplay

/-! # A strip scanner sees exactly the installed marks from that time interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero T] {F : Frame T L} {x : τ → Chime T}
  {t : Stamp N M} {u : Site T}

theorem block_reads_iff (H : B.BlockShows h b F x) :
    (B.observe α b F).get t = some i ↔ B.watches F i ∧ B.trial i = (b,α t) := by
  simp only [observe]
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun he => he ▸ h.choose_spec,fun hi => ?_⟩
    exact B.block_watches_unique _ H h.choose_spec.1 hi.1 h.choose_spec.2 hi.2
  next h => exact iff_of_false (by simp) fun hi => h ⟨i,hi⟩

theorem block_sees_iff (H : B.BlockShows h b F x) :
    (B.observe α b F).sees i ↔ B.watches F i ∧ B.group i = b := by
  refine ⟨fun hi => ⟨?_,B.observed_group α hi⟩,fun hi => ?_⟩
  · obtain ⟨t,ht⟩ := hi
    exact ((B.block_reads_iff h α H).mp ht).1
  refine ⟨α.symm (B.trial i).2,(B.block_reads_iff h α H).mpr ⟨hi.1,?_⟩⟩
  exact Prod.ext hi.2 (α.apply_symm_apply _).symm

theorem block_read_edge (H : B.BlockShows h b F x) (he : (B.observe α b F).get t = some i) :
    ∃ e, x (α t) = some e ∧ F.loc (src e) = (B.path i).x ∧
      F.loc (dst e) = (B.path i).y := by
  obtain ⟨hw,ht⟩ := (B.block_reads_iff h α H).mp he
  let f : ↥(touches F.window) := ⟨_,hw⟩
  exact ⟨F.lens f,(H.2 _ f).mpr ⟨i,ht,rfl⟩,F.lens_src f,F.lens_dst f⟩

theorem block_read_hit (H : B.BlockShows h b F x) (hu : Interior u 1) (hm : meets (x (α t)) u) :
    ∃ i, (B.observe α b F).get t = some i := by
  cases he : x (α t) with
  | none => rw [he] at hm; contradiction
  | some e =>
    rw [he,meets] at hm
    obtain ⟨f,hf⟩ := F.lens_surj (e := e) (by rcases hm with h|h; exact .inl (h.symm ▸ hu); exact .inr (h.symm ▸ hu))
    obtain ⟨i,ht,hi⟩ := (H.2 _ f).mp (by rw [hf,he])
    exact ⟨i,(B.block_reads_iff h α H).mpr ⟨by rw [watches,hi]; exact f.property,ht⟩⟩

theorem block_read_meets (H : B.BlockShows h b F x) (he : (B.observe α b F).get t = some i) :
    meets (x (α t)) u ↔ (B.path i).x = F.loc u ∨ (B.path i).y = F.loc u := by
  obtain ⟨e,hh,h₁,h₂⟩ := B.block_read_edge h α H he
  rw [hh,meets,← h₁,← h₂,F.injective.eq_iff,F.injective.eq_iff]


theorem block_disjoint_seen {G : Frame T L} {y : τ → Chime T}
    (hf : B.BlockShows h b F x) (hg : B.BlockShows h b G y) (hfar : far R F.window G.window)
    (hr : 1 ≤ R) (i : B.Mark) (hi : (B.observe α b F).sees i) :
    ¬(B.observe α b G).sees i :=
  fun hj => hfar.not_shared hr ((B.block_sees_iff h α hf).mp hi).1 ((B.block_sees_iff h α hg).mp hj).1


end Book
end Mott
