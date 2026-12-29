module

public import Sweep.ChainPath

/-! # Dirichlet comparison by local connected sets of bounded overlap -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Y : Type} [Fintype Y] {Q L : ℕ} {U : Finset X} {s : X → Site L} {b : Site L → X}

theorem Next.step (h : Next K Q U x y) (hk : Markov K) (u : X → ℝ) :
    |u x - u y| ≤ Real.sqrt (Q * fee K u y) := by
  have hp (z) : 0 ≤ (K z y + K y z) * (u z - u y)^2 :=
    mul_nonneg (add_nonneg (hk.1 _ _) (hk.1 _ _)) (sq_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have hh := single_le_sum (fun z _ => hp z) (mem_univ x)
  exact (le_mul_of_one_le_left (sq_nonneg _) h.2).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

theorem Connected.bound (h : Connected K Q U x y) (hk : Markov K) (u : X → ℝ) :
    (u x - u y)^2 ≤ #U * (Q:ℝ) * ∑ z ∈ U, fee K u z := by
  let c := fun z => Real.sqrt (Q * fee K u z)
  obtain ⟨S,hS,_,hs⟩ := path_covered (u := u) (U := U) (c := c) (fun _ => Real.sqrt_nonneg _)
    (fun a b he => ⟨he.1,he.step hk u⟩) (show Relation.ReflTransGen (Next K Q U) x y from h)
  have ht := hs.trans (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Real.sqrt_nonneg _))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans ?_
  have he (z) : c z ^ 2 = Q * fee K u z :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg Q) (hk.fee_pos u z))
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he,← mul_sum,mul_assoc]
    using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) c

def Local (K : Matrix X X ℝ) (Q : ℕ) (f g : Y → X) :=
  ∃ W : Y → Finset X, (∀ z, #(W z) ≤ Q) ∧ (∀ x, #{z | x ∈ W z} ≤ Q) ∧
    ∀ z, Connected K Q (W z) (f z) (g z)

theorem overlap (W : Y → Finset X) (h : ∀ x, #{z | x ∈ W z} ≤ Q) (c : X → ℝ)
    (hc : ∀ z, 0 ≤ c z) :
    ∑ z, ∑ x ∈ W z, c x ≤ Q * ∑ x, c x := by
  have he (z) : W z = univ.filter fun x => x ∈ W z := by ext; simp
  simp_rw [show ∀ z, (∑ x ∈ W z, c x) = ∑ x, if x ∈ W z then c x else 0 from
    fun z => by rw [← sum_filter,← he]]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h x)) (hc x)

end Sweep.Chain
