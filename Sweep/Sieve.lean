module

public import Sweep.HeatCube

/-! # Summable envelope for all sides and uniform depletion bound -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem inv_gap {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hab : b^2 = a^2 + 1) :
    1 / (a^2*a) ≤ 4 * (1/a - 1/b) := by
  have hp : 0 < a := by linarith only [ha]
  have he : 1/a - 1/b = 1 / ((a*b)*(a+b)) := by
    field_simp
    linarith only [hab]
  rw [he]
  field_simp
  nlinarith only [hab,sq_nonneg (a-b),ha]

theorem sieve_bound (j : ℕ) :
    sieve j ≤ 4 * (1/Real.sqrt ((j:ℝ)+1) - 1/Real.sqrt (((j+1:ℕ):ℝ)+1)) := by
  have h := inv_gap (a := Real.sqrt ((j:ℝ)+1)) (b := Real.sqrt (((j+1:ℕ):ℝ)+1))
    (Real.one_le_sqrt.mpr (by simp)) (by positivity) (by
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      push_cast
      ring)
  rwa [Real.sq_sqrt (by positivity)] at h

theorem sieve_total (n : ℕ) : ∑ j ∈ range n, sieve j ≤ 4 := by
  refine (sum_le_sum fun j _ => sieve_bound j).trans ?_
  rw [← mul_sum,sum_range_sub' (fun j : ℕ => 1/Real.sqrt ((j:ℝ)+1))]
  simp only [Nat.cast_zero,zero_add,Real.sqrt_one,div_one]
  linarith only [show 0 ≤ 1/Real.sqrt ((n:ℝ)+1) by positivity]

theorem sieve_sum : Summable sieve := by
  apply summable_of_sum_le (c := 4) (fun j => (sieve_pos j).le)
  intro u
  exact (sum_le_sum_of_subset_of_nonneg (subset_range_sup_succ u) fun j _ _ =>
    (sieve_pos j).le).trans (sieve_total _)

theorem fraction_bound (hl : 0 < L) (hv : 1 ≤ v) :
    meanCount (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ) ≤ 4000/v := by
  rw [meanCount,sum_div]
  refine (sum_le_sum fun j _ => norm_q hl hv j).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sieve_total _) (by positivity : 0 ≤ 1000/v)).trans_eq
    (by ring)

theorem cool {v : ℝ} (hv : 2^45 ≤ v) : 1 ≤ v := by linarith only [hv]

theorem fraction_small (hl : 0 < L) (hv : 2^45 ≤ v) :
    meanCount (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ) ≤ 1/32 := by
  refine (fraction_bound hl (cool hv)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [hv]

theorem below (hl : 0 < L) (hv : 2^45 ≤ v) :
    meanCount (mode (L := L) v) (L^3) ≤ ((L^3:ℕ):ℝ) := by
  rw [← div_le_one (by positivity)]
  exact (fraction_small hl hv).trans (by norm_num)


end Bose
end Sweep
