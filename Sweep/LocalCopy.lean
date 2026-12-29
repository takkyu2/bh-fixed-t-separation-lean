module

public import Sweep.LocalWire

/-! # Agreement depends only on a buffered neighbourhood of the patch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}
variable {t : β → Site L} {δ k : ℕ}

variable {K : ℕ} {D' : Switches ι α} {P' : Finset α}


structure Coincide (D D' : Switches ι α) (B C : Finset α) (s : α → Site L)
    (o : Site L) (K : ℕ) : Prop where
  left : shortAt D s o K 1
  right : shortAt D' s o K 1
  same : ∀ w y, separation o (s y) ≤ K → D.run w y = D'.run w y
  mem : ∀ y, separation o (s y) ≤ K → (y ∈ B ↔ y ∈ C)

namespace Coincide
variable (h : Coincide D D' B C s o K)
include h

omit [Fintype α] in
theorem symm : Coincide D' D C B s o K :=
  ⟨h.right,h.left,fun w y hy => (h.same w y hy).symm,fun y hy => (h.mem y hy).symm⟩

theorem large (hb : D.Built) (hb' : D'.Built) (hc' : mesh (D'.run c) P' = C)
    (hx : x ∈ corePart D M B) (hd : separation o (s x)+M+1 ≤ K) :
    x ∈ corePart D' M C := by
  by_contra hn
  have ht := (h.mem _ (by omega : separation o (s x) ≤ K)).mp (core_subset D M _ hx)
  have hu := isle_card D' (mem_sdiff.mpr ⟨ht,hn⟩)
  have near {y} (hy : y ∈ isle D' C x) : separation o (s y) + 1 ≤ K := by
    have hy' := h.right.radius hb' hc' (by omega) ht hy
    have h₁ := sep_triangle o (s x) (s y)
    omega
  have ha : sealedPart D B (isle D' C x) := by
    refine sealed_of_step D hb (fun y hy => (h.mem _ ((Nat.le_succ _).trans (near hy))).mpr
      (mem_filter.mp hy).1) ?_
    intro w y hy hz
    by_cases hq : D.run w y ∈ isle D' C x ∨ y ∈ isle D' C x
    swap
    · tauto
    have h₁ : separation o (s y) ≤ K ∧ separation o (s (D.run w y)) ≤ K := by
      have h₂ := sep_triangle o (s y) (s (D.run w y))
      have h₃ := sep_triangle o (s (D.run w y)) (s y)
      rw [sep_symm (s (D.run w y))] at h₃
      rcases hq with hq|hq
      · have h₄ := near hq
        have h₅ := h.left w y (.inr (by omega))
        omega
      have h₄ := near hq
      have h₅ := h.left w y (.inl (by omega))
      omega
    have he := (h.mem _ h₁.2).mp hz
    rw [h.same w y h₁.1] at he ⊢
    exact isle_walk D' hb' hc' w ((h.mem _ h₁.1).mp hy) he _
  exact not_lt_of_ge hu ((mem_filter.mp hx).2 _ ha (at_isle D' ht))

theorem agrees (hb : D.Built) (hb' : D'.Built)
    (hc : mesh (D.run c) P = B) (hc' : mesh (D'.run c) P' = C)
    (ha : agreement D B s M r R o) (hk : r+M+2 ≤ K) (hk' : R+1 ≤ K) :
    closeAgreement D' C s M r R o := by
  obtain ⟨x,hx,hd,hf⟩ := ha
  refine ⟨x,h.large hb hb' hc' hx (by omega),hd,?_⟩
  intro y hy hd' f hg
  apply hf y (h.symm.large hb' hb hc hy (by omega)) hd' f
  intro w z hz hu ht
  have h₁ := h.left w z (.inl (by omega))
  have h₂ := sep_triangle o (s z) (s (D.run w z))
  have h₃ := (h.mem (D.run w z) (by omega)).mp hu
  rw [h.same w z (by omega)] at h₃ h₁ ⊢
  exact hg w z ((h.mem z (by omega)).mp hz) h₃ ht h₁

end Coincide

end Mott.Wind.Resolvent
