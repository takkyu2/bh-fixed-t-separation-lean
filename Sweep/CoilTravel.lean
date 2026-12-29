module

public import Sweep.CoilRate

/-! # Two bounds for a distant pair, by speed and by spatial energy -/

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

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

def remoteMass (K : Matrix X X ℝ) (s : X → Site L) (R h : ℕ) :=
  ∑ x, ∑ y, remote s R x y * (slow K ^ h) x y

omit [NeZero L] in
theorem remoteMass_pos (hk : Markov K) (s : X → Site L) (R h : ℕ) :
    0 ≤ remoteMass K s R h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (remote_pos _ _ _ _) ((hk.slow_markov.pow h).1 _ _)

omit [NeZero L] in
theorem remote_speed (hk : Markov K) (hs : UnitRange K s) (R h : ℕ) :
    R * remoteMass K s R h ≤ h * (Fintype.card X:ℝ) := by
  have hh := hk.slow_markov.pow h
  have he (x y : X) :
      R * (remote s R x y * (slow K ^ h) x y) ≤ h * (slow K ^ h) x y := by
    rcases (hh.1 x y).eq_or_lt with he|he
    · rw [← he]; simp
    unfold remote
    split
    next hr =>
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hr.le.trans (hs.lazy.power hk.slow_markov he))) he.le
    rw [zero_mul,mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) he.le
  unfold remoteMass
  simp only [mul_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => he x y).trans_eq ?_
  simp only [← mul_sum,hh.2.1,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact mul_comm _ _

theorem Compare.remote_energy (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (R : ℕ) (hh : h ≤ window Q L) :
    (R:ℝ)^2 * remoteMass K s R h ≤ h * journey s q₃ Q := by
  refine le_trans ?_ (hc.traverse hk hs hh)
  simp only [remoteMass,mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((hk.slow_markov.pow h).1 _ _)
  unfold remote
  split
  next he =>
    rw [mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr he.le) _
  rw [mul_zero]
  exact sq_nonneg _

theorem Compare.remote_sum (hc : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : 0 < R) (h : ℕ) :
    ∑ k ∈ range (window Q L), excursions K s R h k ≤ spaceCost Q D / R * remoteMass K s R h := by
  simp only [excursions,remoteMass,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum,mul_comm (spaceCost Q D / R)]
  unfold remote
  split
  next he =>
    exact mul_le_mul_of_nonneg_left (hc.off_diag hk hs hd
      (he.le.trans_eq (sep_symm _ _)) hr le_rfl)
      (mul_nonneg zero_le_one ((hk.slow_markov.pow h).1 _ _))
  rw [zero_mul,zero_mul,zero_mul]

end Sweep.Chain
