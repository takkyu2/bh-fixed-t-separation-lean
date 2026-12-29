module

public import Sweep.ThermalSum

/-! # Tensorization and a uniform excited trace estimate -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem cube_algebra {z b : ℝ} (hz : 0 ≤ z) (hl : z ≤ 6*b)
    (hs : z ≤ 36*b^3) : (1+z)^3-1 ≤ 1000*b^3 := by
  have h₁ := pow_le_pow_left₀ hz hl 3
  have h₂ := mul_nonneg hz (sq_nonneg (z-1))
  linarith only [h₁,h₂,hs,hz]

theorem peak_power {t : ℝ} (hl : 0 < L) (ht : 0 < t) :
    (peak L t)^3 - 1 ≤ 1000 * (L / Real.sqrt t)^3 := by
  obtain _|n := L
  · omega
  have hh := one_peak ht.le n
  have hp : 0 < Real.sqrt t / ((n+1:ℕ):ℝ) := by positivity
  have ha := step_upper hp n
  have h := cube_algebra (b := ((n+1:ℕ):ℝ)/Real.sqrt t) hh.1
    (hh.2.trans (mul_le_mul_of_nonneg_left
      (ha.1.trans_eq (by rw [one_div,inv_div])) (by norm_num))) (hh.2.trans (by
        refine (mul_le_mul_of_nonneg_left ha.2 (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
        rw [div_pow,div_div_eq_mul_div]
        ring))
  rwa [add_sub_cancel] at h

theorem mode_product (v : ℝ) (j : ℕ) (k : Site L) :
    mode v k ^ (j+1) = ∏ i, heatLine (v*((j:ℝ)+1)) (angle (k i)) := by
  unfold mode heatLine gap bandEnergy
  rw [← Real.exp_nat_mul,← Real.exp_sum,mul_sum,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem cube_trace (L : ℕ) (v : ℝ) (j : ℕ) :
    powers (mode (L := L) v) (j+1) = (peak L (v*((j:ℝ)+1)))^3 := by
  have h := Fintype.prod_sum (κ := fun _ : Axis => Fin L)
    (fun _ k => heatLine (v*((j:ℝ)+1)) (angle k))
  simp only [prod_const,card_univ,Axis,Fintype.card_fin] at h
  simp only [powers,mode_product]
  exact h.symm

def sieve (j : ℕ) : ℝ := 1 / (((j:ℝ)+1) * Real.sqrt ((j:ℝ)+1))

theorem sieve_pos (j : ℕ) : 0 < sieve j := by unfold sieve; positivity

theorem norm_q (hl : 0 < L) (hv : 1 ≤ v) (j : ℕ) :
    q (mode (L := L) v) j / ((L^3:ℕ):ℝ) ≤ (1000/v) * sieve j := by
  have hv' : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have ht : 0 < v*((j:ℝ)+1) := by positivity
  rw [q,cube_trace]
  refine (div_le_div_of_nonneg_right (peak_power hl ht) (by positivity)).trans ?_
  rw [div_pow,pow_succ (Real.sqrt _),Real.sq_sqrt ht.le,Real.sqrt_mul hv'.le,
    Nat.cast_pow,sieve]
  field_simp
  nlinarith only [Real.one_le_sqrt.mpr hv]


end Bose
end Sweep
