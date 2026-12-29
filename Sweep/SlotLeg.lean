module

public import Sweep.SlotBands

/-! # Counting all active vertices visited by each physical label -/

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

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder Wind.Scale Short
variable {η : ℝ} {m₁ : ℕ} {u : Cutoffs}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)


open Mott.Patch Wind Wind.Recorder

include ha α in
omit [NeZero (3*H)] [DecidableEq τ] in
theorem clip_card (hcal : B.cal = h.book D)
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (ht : B.boundedBands h (inRadius ℓ)) (hJ : B.crowdedFilm J)
    (c : Toss B.Mark) (A : Finset (Port p n m))
    (hA : A ∈ loops (dial (B.contacts.replace c π))) :
    #(clip (activeFilm B) A) ≤ #(sectionLabels (sectionAt (0,0)) A) * m₁ := by
  have hw : width (rangeIn ℓ k N M) ≤ L := by
    have h₁ := hs.fits
    have h₂ := inRadius_pos ℓ
    unfold width rangeIn
    unfold scope rangeIn at h₁
    omega
  let R := rangeIn ℓ k N M
  let V := fun a => univ.filter (fun z : activeFilm B => separation (B.address a) (B.placed z) ≤ R)
  rw [at_section _ hA]
  have hh : clip (activeFilm B) A ⊆ (A.image (past (B.contacts.replace c π))).biUnion V := by
    intro z hz
    refine mem_biUnion.mpr ⟨pathLabel B π c z,
      mem_image.mpr ⟨z.val,clip_mem.mp hz,rfl⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hp := B.actual_pace h (B.framed h hcal) ha c ht z
    rw [stamp_count α] at hp
    exact hp.trans (Nat.le_add_left _ _)
  refine (card_le_card hh).trans (card_biUnion_le_card_mul _ _ m₁ fun a _ => ?_)
  exact (packed_set hw (s:=B.placed) hJ (o:=B.address a) (fun z hz =>
    (mem_filter.mp hz).2)).trans (hs.sites.trans hs.nested)

theorem hits_of_larger {A : Type} [Fintype A] {f : Perm A} {X Y : Finset A}
    (hx : transversal f X) (hy : X ⊆ Y) : transversal f Y :=
  fun C hc => (hx C hc).mono (fun _ h' => mem_inter.mpr ⟨(mem_inter.mp h').1,hy (mem_inter.mp h').2⟩)

omit [NeZero L] [NeZero (3*H)] [DecidableEq τ] in
theorem active_hits (π : Reel p n m) : transversal (dial π) (activeFilm B) := by
  exact hits_of_larger (row_hits π) (fun _ hz => mem_union_left _ (mem_union_left _ hz))

end Book
end Mott
