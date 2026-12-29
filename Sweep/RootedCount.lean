module

public import Sweep.RootedList

/-! # Counting ordered cycle placements and their unrestricted closing permutations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p k n : ℕ}

theorem rooted_count (σ : Equiv.Perm X) (a : X) (hn : Fintype.card X = k+1+p) :
    (∑ e : Index (k+1) p ≃ X, if rooted σ a e then (1:ℝ) else 0) =
      (if span σ a = k+1 then (p.factorial:ℝ) else 0) := by
  by_cases hk : span σ a = k+1
  · obtain ⟨u,hu⟩ := rooted.exists_base hn hk
    rw [ite_eq_left hk]
    have hh := fixed_images (Equiv.refl _) u (fun _ => (1:ℝ))
    simp only [Equiv.refl_apply,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hh
    refine (sum_congr rfl fun e _ => ?_).trans hh
    by_cases h : rooted σ a e
    · rw [ite_eq_left h]; exact (ite_eq_left ((hu.same _).mp h)).symm
    rw [ite_eq_right h]; exact (ite_eq_right (mt (hu.same e).mpr h)).symm
  have he (e : Index (k+1) p ≃ X) : ¬rooted σ a e := fun he => hk he.length
  simp [he,hk]

def seamPerm (e : Index k p ≃ X) (τ : Equiv.Perm (Fin p)) : Equiv.Perm X :=
  e.permCongr ((finRotate k).sumCongr τ)

omit [Fintype X] [DecidableEq X] in
theorem carried (e : Index k p ≃ X) (τ : Equiv.Perm (Fin p)) (z : Index k p) :
    seamPerm e τ (e z) = e (((finRotate k).sumCongr τ) z) := by
  simp [seamPerm]

theorem along_sum (e : Index k p ≃ X) (f : Equiv.Perm X → ℝ) :
    (∑ σ, if along σ e then f σ else 0) = ∑ τ, f (seamPerm e τ) := by
  let u := ((finRotate k).sumCongr (Equiv.refl (Fin p))).trans e
  have he (τ : Equiv.Perm (Fin p)) : paste e u τ = seamPerm e τ := by
    apply Equiv.ext
    intro x
    obtain ⟨i|j,rfl⟩ := e.surjective x
    · rw [paste_left,carried]; rfl
    rw [paste_right,carried]; rfl
  have hh := fixed_images e u f
  simp only [he] at hh
  refine (sum_congr rfl fun σ _ => ?_).trans hh
  by_cases h : along σ e
  · rw [ite_eq_left h,ite_eq_left (show ∀ i, σ (e (.inl i)) = u (.inl i) from h)]
  rw [ite_eq_right h,ite_eq_right (show ¬∀ i, σ (e (.inl i)) = u (.inl i) from h)]

theorem placed_sum (e : Index (k+1) p ≃ X) (f : Equiv.Perm X → ℝ) :
    (∑ σ, ∑ a : X, (if rooted σ a e then (1:ℝ) else 0) * f σ) =
      ∑ τ, f (seamPerm e τ) := by
  rw [← along_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (e (.inl 0)) (mem_univ _)]
  · simp [rooted,ite_mul]
  exact fun a _ h => by simp [rooted,h.symm]

end Sweep.Loops

