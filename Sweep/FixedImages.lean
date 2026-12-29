module

public import Mathlib

/-! # Summing unrestricted permutations after fixing the images of a list of labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p k n : ℕ}

abbrev Index (k p : ℕ) := Fin k ⊕ Fin p

def paste (e : Index k p ≃ X) (u : Index k p ≃ Y) (τ : Equiv.Perm (Fin p)) : X ≃ Y :=
  (e.symm.trans (Equiv.sumCongr (Equiv.refl (Fin k)) τ)).trans u

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem paste_left (e : Index k p ≃ X) (u : Index k p ≃ Y)
    (τ : Equiv.Perm (Fin p)) (i : Fin k) : paste e u τ (e (.inl i)) = u (.inl i) := by
  simp [paste]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
@[simp] theorem paste_right (e : Index k p ≃ X) (u : Index k p ≃ Y)
    (τ : Equiv.Perm (Fin p)) (i : Fin p) : paste e u τ (e (.inr i)) = u (.inr (τ i)) := by
  simp [paste]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem paste_inj (e : Index k p ≃ X) (u : Index k p ≃ Y) : Function.Injective (paste e u) := by
  intro τ σ he
  apply Equiv.ext
  intro i
  have hh := DFunLike.congr_fun he (e (.inr i))
  simpa using hh

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem paste_onto (e : Index k p ≃ X) (u : Index k p ≃ Y)
    (σ : X ≃ Y) (h : ∀ i : Fin k, σ (e (.inl i)) = u (.inl i)) :
    ∃ τ, paste e u τ = σ := by
  have hr (i : Fin p) : ∃ j : Fin p, u (.inr j) = σ (e (.inr i)) := by
    obtain ⟨a|b,he⟩ := u.surjective (σ (e (.inr i)))
    · have ht := e.injective (σ.injective ((h a).trans he))
      contradiction
    exact ⟨b,he⟩
  choose f hf using hr
  have hi : Function.Injective f := by
    intro i j he
    exact Sum.inr.inj (e.injective (σ.injective ((hf i).symm.trans (he.symm ▸ hf j))))
  let τ := Equiv.ofBijective f (⟨hi,Finite.surjective_of_injective hi⟩)
  refine ⟨τ,?_⟩
  ext x
  obtain ⟨a|b,rfl⟩ := e.surjective x
  · rw [paste_left,h]
  rw [paste_right]; exact hf _

theorem fixed_images (e : Index k p ≃ X) (u : Index k p ≃ Y) (f : (X ≃ Y) → ℝ) :
    (∑ σ : X ≃ Y, if ∀ i, σ (e (.inl i)) = u (.inl i) then f σ else 0) =
      ∑ τ, f (paste e u τ) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun τ _ => paste e u τ)
    (fun τ _ => mem_filter.mpr ⟨mem_univ _,paste_left _ _ _⟩)
    (fun _ _ _ _ he => paste_inj e u he) ?_ (fun _ _ => rfl)
  intro σ hσ
  obtain ⟨τ,hτ⟩ := paste_onto e u σ (mem_filter.mp hσ).2
  exact ⟨τ,mem_univ _,hτ⟩

end Sweep.Loops

