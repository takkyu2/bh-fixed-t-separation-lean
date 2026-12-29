module

public import Sweep.Law

/-! # Exact mean cycle size and a volume-uniform bound on pair probability -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem fraction_sum (σ : Perm L) :
    ∑ k ∈ range (L^3), fraction k σ = Mott.tag σ := by
  unfold fraction Mott.tag
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : (range (L^3)).filter (· < (orbit σ j).card) = range (orbit σ j).card := by
    ext k
    rw [mem_filter,mem_range,mem_range]
    have h : (orbit σ j).card ≤ L^3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

theorem tail_sum (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 3 ≤ L) :
    ∑ k ∈ range (L^3), tail v g k L = 1 + (((L^3:ℕ):ℝ)-1) * P₂ v g L := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  unfold tail P₂
  rw [sum_comm]
  simp only [← mul_sum,fraction_sum,Mott.tag_eq hn,mul_add,mul_one,sum_add_distrib,
    law_total L hv hg]
  rw [mul_sum]
  exact congrArg (1 + ·) (sum_congr rfl fun σ _ =>
    mul_left_comm (law v g σ) _ (pair σ))

theorem inverse_volume {A : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 3 ≤ L) (ha : 0 ≤ A)
    (h : ∀ k, tail v g k L ≤ A * Real.exp (-(k:ℝ)/4)) :
    P₂ v g L ≤ 5*A/((L^3:ℕ):ℝ) := by
  have hh : (0:ℝ) < (L^3:ℕ) := by exact_mod_cast pow_pos (by omega : 0 < L) 3
  have h₁ : Real.exp (-(1/4)) ≤ 4/5 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (1/4)]
  have h₂ (k : ℕ) : Real.exp (-(k:ℝ)/4) ≤ (4/5:ℝ)^k := by
    have he := pow_le_pow_left₀ (Real.exp_pos _).le h₁ k
    rw [← Real.exp_nat_mul] at he
    exact (congrArg Real.exp (by ring : -(k:ℝ)/4 = k * (-(1/4)))).le.trans he
  rw [le_div_iff₀ hh]
  calc
    _ ≤ ∑ k ∈ range (L^3), tail v g k L := by
      rw [tail_sum hv hg hl]
      linarith only [(pair_unit hv hg hl).2]
    _ ≤ ∑ k ∈ range (L^3), A * (4/5:ℝ)^k :=
      sum_le_sum fun k _ => (h k).trans (mul_le_mul_of_nonneg_left (h₂ k) ha)
    _ ≤ _ := by
      rw [← mul_sum,mul_comm 5]
      exact mul_le_mul_of_nonneg_left (by
        linarith [geom_sum_mul (4/5:ℝ) (L^3),pow_nonneg (by norm_num : (0:ℝ) ≤ 4/5) (L^3)]) ha

end Sweep
