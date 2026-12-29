module

public import Sweep.CrossTotal

/-! # Avoiding the neighbourhoods of two exceptional sites in the cubic torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {L R r H W K : ℕ} [NeZero L] {v o a b z : Site L} {i j : Axis}


def farBoth (a b : Site L) (R : ℕ) (z : Site L) :=
  R < separation z a ∧ R < separation z b

def vacant (a b : Site L) (H : ℕ) (z : Site L) :=
  ∀ i, H < ringSep (z i) (a i) ∧ H < ringSep (z i) (b i)

def reserve (H r : ℕ) := r + 30*(H+1)

omit [NeZero L] in
theorem gap_three (p h x y : ℕ) :
    ∃ k, p ≤ k ∧ k ≤ p+4*h+2 ∧ h < Nat.dist k x ∧ h < Nat.dist k y := by
  by_cases ha : h < Nat.dist p x ∧ h < Nat.dist p y
  · exact ⟨p,le_rfl,by omega,ha⟩
  by_cases hb : h < Nat.dist (p+2*h+1) x ∧ h < Nat.dist (p+2*h+1) y
  · exact ⟨p+2*h+1,by omega,by omega,hb⟩
  refine ⟨p+4*h+2,by omega,le_rfl,?_⟩
  unfold Nat.dist at *
  omega

omit [NeZero L] in
theorem ring_spare (o a b : Fin L) (hL : 2*(4*H+2) ≤ L) :
    ∃ z : Fin L, ringSep o z ≤ 4*H+2 ∧ H < ringSep z a ∧ H < ringSep z b := by
  obtain ⟨k,_,hk,ha,hb⟩ := gap_three 0 H (ringSep o a) (ringSep o b)
  have hh : 2*k ≤ L := by omega
  have hx : ∃ u : Fin L, ringSep o u = k := by
    by_cases hx : o.val + k < L
    · exact ⟨⟨_,hx⟩,by unfold ringSep Nat.dist; dsimp; omega⟩
    refine ⟨⟨o.val - k,by omega⟩,?_⟩
    unfold ringSep Nat.dist; dsimp; omega
  obtain ⟨z,hz⟩ := hx
  have h (t : Fin L) (ht : H < Nat.dist k (ringSep o t)) : H < ringSep z t := by
    have h₁ := ringSep_triangle o z t
    have h₂ := ringSep_triangle o t z
    rw [Circle.dist_symm t z] at h₂
    unfold Nat.dist at ht; omega
  exact ⟨z,by omega,h _ ha,h _ hb⟩

omit [NeZero L] in
theorem find_vacant (o a b : Site L) (r : ℕ) (hL : 2*(4*H+2) ≤ L) :
    ∃ z, vacant a b H z ∧ separation o z ≤ reserve H r := by
  choose z hz ht using fun i => ring_spare (o i) (a i) (b i) hL
  refine ⟨z,ht,?_⟩
  have hh := sum_le_sum (s := univ) fun i _ => hz i
  rw [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,smul_eq_mul] at hh
  refine hh.trans ?_
  unfold reserve; omega

omit [NeZero L] in
theorem find_shell (o a b : Site L) (H r : ℕ) :
    ∃ k, r+1 ≤ k ∧ k ≤ reserve H r ∧
      ∀ z, k ≤ separation o z → separation o z ≤ k+1 → farBoth a b (3*H) z := by
  obtain ⟨k,hk,hw,ha,hb⟩ := gap_three (r+1) (3*H+1) (separation o a) (separation o b)
  refine ⟨k,hk,by unfold reserve; omega,fun z hz h₁ => ?_⟩
  have hh (t : Site L) (ht : 3*H+1 < Nat.dist k (separation o t)) : 3*H < separation z t := by
    have hx := sep_triangle o z t
    have hy := sep_triangle o t z
    rw [sep_symm t z] at hy
    unfold Nat.dist at ht; omega
  exact ⟨hh _ ha,hh _ hb⟩

end Mott.Wind.Resolvent
