module

public import Sweep.EscapeHeat

/-! # A harmonic sum bound on the early returns -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {L Q t N : ℕ} {R : Matrix X X ℝ} {d : ℝ}

open Mott (separation sep_triangle sep_self)
variable [NeZero L] {s : X → Site L} {b : Site L → X}


theorem dyadic_harmonic (h : n ≤ 2^N) :
    (∑ j ∈ range n, 1 / ((j:ℝ)+1)) ≤ (N:ℝ)+1 := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h) (f := fun j : ℕ => 1/((j:ℝ)+1))
    (fun _ _ _ => by positivity)).trans ?_
  clear h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    refine add_le_add ih ?_
    refine (sum_le_sum (g := fun _ => 1/((2^N:ℕ):ℝ)) fun j _ => ?_).trans ?_
    · refine one_div_le_one_div_of_le (by positivity) ?_
      exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
    rw [sum_const,card_range,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

def Detached (K : Matrix X X ℝ) (s : X → Site L) (x : X) (t : ℕ) :=
  (∀ i j, K i j ≠ 0 → j ≠ x → separation (s i) (s j) ≤ 1) ∧
    ∀ i, K i x ≠ 0 → t^2 ≤ separation (s x) (s i)

theorem Compare.late (h : Compare K s b Q) (hk : Markov K)
    (hf : Detached K s x t) (ht : 1 ≤ t)
    (hn : n+1 ≤ window Q L) (j : X) (hj : K j x ≠ 0) :
    (slow K ^ n) x j ≤ entranceCost Q / t * (1/((n:ℝ)+1)) := by
  have : 0 < (t:ℝ) := by exact_mod_cast ht
  have hp := entrance_pos Q
  by_cases he : (slow K ^ n) x j = 0
  · rw [he]; positivity
  have h₁ := (hf.2 j hj).trans (radius_from_source hf.1 he)
  have h₂ : (t:ℝ) ≤ Real.sqrt (n+1:ℝ) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    exact (show (t:ℝ)^2 ≤ n by exact_mod_cast h₁).trans (le_add_of_nonneg_right zero_le_one)
  have hh := h.half_heat hk hn x j
  rw [pow_succ,Real.sq_sqrt (by positivity)] at hh
  rw [mul_one_div,div_div,le_div_iff₀ (by positivity)]
  rw [mul_comm _ ((t:ℝ)*_),mul_comm (t:ℝ)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity))
    ((hk.slow_markov.pow n).1 _ _)).trans hh

theorem Compare.delay (h : Compare K s b Q) (hk : Markov K)
    (hf : Detached K s x t) (ht : 1 ≤ t)
    (hn : n+1 ≤ window Q L) :
    (K * slow K ^ n) x x ≤ entranceCost Q / t * (1/((n:ℝ)+1)) := by
  have hc : Commute K (slow K) := by
    change K * slow K = slow K * K
    rw [slow,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,one_mul,mul_one]
  rw [(hc.pow_right n).eq,Matrix.mul_apply]
  refine (sum_le_sum (g := fun j => (entranceCost Q / t * (1/((n:ℝ)+1))) * K j x)
    fun j _ => ?_).trans_eq (by rw [← mul_sum,hk.2.2,mul_one])
  by_cases hj : K j x = 0
  · simp [hj]
  exact mul_le_mul_of_nonneg_right (h.late hk hf ht hn j hj) (hk.1 _ _)

end Sweep.Chain
