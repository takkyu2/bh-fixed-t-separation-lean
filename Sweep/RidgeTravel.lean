module

public import Sweep.RidgeWalk

/-! # From three lifted charges to intrinsic displacement of a slow walk -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

omit [NeZero L] in
theorem arc_minimum (x z : Fin L) (k : ℤ) :
    (ringSep x z:ℝ) ≤ |(z.val:ℝ) - x.val + L*k| := by
  have ht : (ringSep x z:ℤ) ≤ |(z.val:ℤ) - x.val + L*k| := by
    have ht := le_abs_self ((z.val:ℤ) - x.val + L*k)
    have hu := neg_le_abs ((z.val:ℤ) - x.val + L*k)
    unfold ringSep Nat.dist
    rcases lt_trichotomy k 0 with h|rfl|h
    · have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg L)
      rw [mul_neg_one] at hh
      omega
    · rw [mul_zero] at ht hu ⊢; omega
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg L)
    rw [mul_one] at hh
    omega
  have hh := Int.cast_le (R := ℝ) |>.mpr ht
  push_cast at hh
  exact hh

omit [NeZero L] in
theorem Lift.axis_cost (hk : Markov K) (hf : Lift K q (location s i) L)
    (n : ℕ) (x z : X) :
    (ringSep (s x i) (s z i):ℝ)^2 * (slow K ^ n) x z ≤ walk K q n x z (fun t => t^2) := by
  rw [← walk_value K q]
  apply hf.mono hk
  intro e he
  obtain ⟨_,k,rfl⟩ := he
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (arc_minimum (s x i) (s z i) k) 2).trans_eq (sq_abs _)

def Cubic (K : Matrix X X ℝ) (s : X → Site L) (q : Axis → X → ℝ) :=
  UnitRange K s ∧ ∀ i, Lift K (q i) (location s i) L

variable {q₃ : Axis → X → ℝ}

omit [NeZero L] in
theorem Cubic.stride (h : Cubic K s q₃) (hk : Markov K) (n : ℕ) (x z : X) :
    (separation (s x) (s z):ℝ)^2 * (slow K ^ n) x z ≤
      3 * ∑ i, walk K (q₃ i) n x z (fun t => t^2) := by
  have ht := sum_mul_sq_le_sq_mul_sq univ (fun _ : Axis => (1:ℝ))
    (fun i => (ringSep (s x i) (s z i):ℝ))
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,card_univ,Axis,Fintype.card_fin,
    Nat.cast_ofNat] at ht
  unfold separation
  rw [Nat.cast_sum]
  refine (mul_le_mul_of_nonneg_right ht ((hk.slow_markov.pow n).1 x z)).trans ?_
  rw [mul_assoc,sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (h.2 i).axis_cost hk _ _ _) (by norm_num)

end Sweep.Chain
