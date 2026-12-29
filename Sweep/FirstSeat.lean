module

public import Sweep.Model

/-! # Deleting one seat of a permutation and recording its exact cycle length -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

abbrev SnX (n : ℕ) := Equiv.Perm (Fin n)

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def number (σ : SnX n) (i : Fin n) : ℕ :=
  ∑ k, if σ.SameCycle i k then 1 else 0

theorem number_pos (σ : SnX n) (i : Fin n) : 0 < number σ i := by
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _, by rw [ite_eq_left (Equiv.Perm.SameCycle.rfl)];decide⟩

theorem number_le (σ : SnX n) (i : Fin n) : number σ i ≤ n := by
  refine le_trans (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> decide)) ?_
  simp

theorem number_move (σ u : SnX n) (i : Fin n) :
    number (u * σ * u⁻¹) (u i) = number σ i := by
  unfold number
  rw [← Equiv.sum_comp u]
  simp [Equiv.Perm.sameCycle_conj]

def first (p : Fin (n+1)) (σ : SnX n) := Equiv.Perm.decomposeFin.symm (p,σ)

@[simp] theorem first_zero (p : Fin (n+1)) (σ : SnX n) : first p σ 0 = p :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

@[simp] theorem first_succ (p : Fin (n+1)) (σ : SnX n) (i : Fin n) :
    first p σ i.succ = Equiv.swap 0 p (σ i).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ _ _ _

theorem number_fix (σ : SnX n) : number (first 0 σ) 0 = 1 := by
  have hh (j : Fin n) : ¬(first 0 σ).SameCycle 0 j.succ := by
    intro h
    obtain ⟨m,hm⟩ := h.exists_nat_pow_eq
    have he : (first 0 σ ^ m) 0 = 0 := by
      clear hm
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ,Equiv.Perm.mul_apply,first_zero,ih]
    exact j.succ_ne_zero (hm.symm.trans he)
  rw [number,Fin.sum_univ_succ,ite_eq_left Equiv.Perm.SameCycle.rfl]
  simp [hh]

theorem seat_cycle (σ : SnX n) (i k : Fin n) :
    (first i.succ σ).SameCycle 0 k.succ ↔ σ.SameCycle i k := by
  let τ := first i.succ σ
  have ho : τ 0 = i.succ := first_zero _ _
  have hz (x : Fin n) : τ x.succ = if σ x = i then 0 else (σ x).succ := by
    by_cases h : σ x = i
    · simp [τ,h]
    simp [τ,h,Equiv.swap_apply_of_ne_of_ne (σ x).succ_ne_zero (show (σ x).succ ≠ i.succ by simpa using h)]
  have ht : τ.SameCycle 0 i.succ := by
    rw [← ho]
    exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
  constructor
  · let P : Fin (n+1) → Prop := Fin.cases True (fun x => σ.SameCycle i x)
    have hs (x : Fin (n+1)) (h : P x) : P (τ x) := by
      cases x using Fin.cases with
      | zero => rw [ho]; exact Equiv.Perm.SameCycle.rfl
      | succ x =>
        rw [hz]
        split
        · trivial
        exact Equiv.Perm.sameCycle_apply_right.mpr (show σ.SameCycle i x from h)
    intro h
    obtain ⟨m,hm⟩ := h.exists_nat_pow_eq
    have h₀ : P ((τ ^ m) 0) := by
      clear hm
      induction m with
      | zero => trivial
      | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact hs _ ih
    rw [show (τ ^ m) 0 = k.succ from hm] at h₀
    exact h₀
  intro h
  obtain ⟨m,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    by_cases h : σ ((σ^m) i) = i
    · rw [h]; exact ht
    have he := Equiv.Perm.sameCycle_apply_right.mpr ih
    rw [hz,ite_eq_right h] at he
    exact he

theorem number_insert (σ : SnX n) (i : Fin n) :
    number (first i.succ σ) 0 = number σ i + 1 := by
  rw [number,Fin.sum_univ_succ,ite_eq_left Equiv.Perm.SameCycle.rfl,add_comm]
  simp only [number,seat_cycle]

end Bose
end Sweep
