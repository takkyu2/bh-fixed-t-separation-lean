module

public import Sweep.StationaryMass

/-! # Restoring the distinguished particle by an insertion into the predecessor's cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem absent (ht : τ i = i) (hk : k ≠ i) : i ∉ orbit τ k := by
  intro h
  have hh : k ∈ orbit τ i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.symm⟩
  apply hk
  rwa [fixed_orbit ht,mem_singleton] at hh

theorem orbit_insert (ht : τ i = i) (hk : k ≠ i) :
    orbit (τ * Equiv.swap i k) i = insert i (orbit τ k) := by
  let σ := τ * Equiv.swap i k
  have hi : σ i = τ k := by simp [σ]
  have h₁ : σ k = i := by simp [σ,ht]
  have ho (j) (h : j ≠ i) (h' : j ≠ k) : σ j = τ j := by
    simp [σ,Equiv.swap_apply_of_ne_of_ne h h']
  ext j
  change j ∈ orbit σ i ↔ _
  simp only [mem_insert,orbit,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    obtain ⟨m,rfl⟩ := he.exists_nat_pow_eq
    clear he
    induction m with
    | zero => exact .inl rfl
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h,hi]
        exact .inr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
      by_cases h₂ : (σ^m) i = k
      · exact .inl (by rw [h₂,h₁])
      by_cases h₃ : (σ^m) i = i
      · rw [h₃,hi]; exact .inr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
      rw [ho _ h₃ h₂]
      exact .inr (Equiv.Perm.sameCycle_apply_right.mpr h)
  rintro (rfl|h)
  · exact .rfl
  obtain ⟨m,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero =>
    change σ.SameCycle i k
    exact Equiv.Perm.sameCycle_apply_right.mp (by rw [h₁])
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    by_cases h₂ : (τ^m) k = k
    · rw [h₂,← hi]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
    have hn : (τ^m) k ≠ i := by
      intro hh
      exact absent ht hk (mem_filter.mpr ⟨mem_univ _,hh ▸
        (show τ.SameCycle k ((τ^m) k) from Equiv.Perm.sameCycle_pow_right.mpr .rfl)⟩)
    rw [← ho _ hn h₂]
    exact Equiv.Perm.sameCycle_apply_right.mpr ih

theorem orbit_length (ht : τ i = i) (hk : k ≠ i) :
    (orbit (τ * Equiv.swap i k) i).card = (orbit τ k).card+1 := by
  rw [orbit_insert ht hk,card_insert_of_notMem (absent ht hk)]

end Kernel
end Sweep
