module

public import Sweep.TagSeries

/-! # A sum over any subgroup of closing permutations is a positive multiple of a projection -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

abbrev M (L : ℕ) := Matrix (Config L) (Config L) ℝ
variable (H₀ : Subgroup (Perm L))


def joiner : M L := Matrix.of fun x y =>
  ∑ r : H₀, if rename r.val y = x then 1 else 0

theorem flipped (r : H₀) (x y : Config L) :
    rename (r⁻¹ : H₀).val x = y ↔ rename r.val y = x :=
  (rename r.val).symm_apply_eq.trans eq_comm

theorem seal_symm : (joiner H₀)ᵀ = joiner H₀ := by
  ext x y
  rw [transpose_apply,joiner,of_apply,of_apply,← Equiv.sum_comp (Equiv.inv H₀)]
  refine sum_congr rfl fun r _ => ?_
  simp only [Equiv.inv_apply,flipped]

theorem right_seal (K : M L) (x y : Config L) :
    (K * joiner H₀) x y = ∑ r : H₀, K x (rename r.val y) := by
  simp only [Matrix.mul_apply,joiner,of_apply,mul_sum]
  rw [sum_comm]
  simp [mul_ite]

theorem left_seal (K : M L) (x y : Config L) :
    (joiner H₀ * K) x y = ∑ r : H₀, K (rename r.val x) y := by
  rw [← transpose_apply (joiner H₀ * K) y x,transpose_mul,seal_symm,right_seal]
  rfl

theorem twice : joiner H₀ * joiner H₀ = (Fintype.card H₀:ℝ) • joiner H₀ := by
  ext x y
  rw [right_seal,Matrix.smul_apply,smul_eq_mul,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_congr rfl fun r _ => ?_
  rw [joiner,of_apply,of_apply]
  exact Equiv.sum_comp (Equiv.mulLeft r) (fun s : H₀ => if rename s.val y = x then (1:ℝ) else 0)

theorem sealed_trace (K : M L) :
    trace (joiner H₀ * K) = ∑ r : H₀, ∑ x, K x (x ∘ r.val) := by
  rw [trace_mul_comm,trace]
  simp only [diag_apply,right_seal]
  exact sum_comm

theorem commutes (A : M L) (h : ∀ σ : Perm L, ∀ x y, A (rename σ x) (rename σ y) = A x y) :
    Commute (joiner H₀) A := by
  change joiner H₀ * A = A * joiner H₀
  ext x y
  rw [left_seal,right_seal,← Equiv.sum_comp (Equiv.inv H₀)]
  refine sum_congr rfl fun r _ => ?_
  change A ((rename r.val).symm x) y = _
  rw [← h r.val,Equiv.apply_symm_apply]

end Sweep.Current
