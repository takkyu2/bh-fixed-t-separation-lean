module

public import Sweep.GreenHeat

/-! # Green mass of all modes below an inverse length, including momentum zero -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


def density (R : ℝ) (k : Site L) := (Real.exp (R^2 * delta k) - 1)⁻¹

theorem density_pos (hr : 0 < R) (k : Site L) : 0 < density R k :=
  inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (mass_pos _))))

theorem geo (hr : 0 < R) (k : Site L) :
    HasSum (fun j : ℕ => thermal R k ^ (j+1)) (density R k) := by
  have h := (hasSum_geometric_of_lt_one (thermal_pos R k).le (thermal_lt hr k)).mul_right (thermal R k)
  simp only [pow_succ]
  convert h using 1
  rw [thermal,density,neg_mul,Real.exp_neg,← _root_.mul_inv_rev,mul_sub,mul_one,
    mul_inv_cancel₀ (Real.exp_pos _).ne']

theorem zero_density (L : ℕ) [NeZero L] (hr : 0 < R) (hl : R ≤ L) :
    density R (0 : Site L) ≤ ((L:ℝ)/R)^3 := by
  have hp := side_pos L
  have he : R^2 * delta (0:Site L) = (R/L)^2 := by
    simp [delta,gap,angle,mul_pow,div_eq_mul_inv]
  rw [density,he]
  have ht := Real.add_one_le_exp ((R/L)^2)
  refine (inv_anti₀ (by positivity : 0 < (R/(L:ℝ))^2)
    (by linarith only [ht] : (R/L)^2 ≤ Real.exp ((R/L)^2) - 1)).trans ?_
  rw [← inv_pow,inv_div]
  exact pow_le_pow_right₀ ((one_le_div hr).mpr hl) (by decide)

theorem density_sum (L : ℕ) [NeZero L] (hr : 0 < R) (hl : R ≤ L) :
    ∑ k : Site L, density R k ≤ 4001 * ((L:ℝ)/R)^3 := by
  have ht := hasSum_sum (s := univ) (fun k _ => geo hr (k : Site L))
  have hu := (geo hr (0:Site L)).add (sieve_sum.hasSum.mul_left (1000 * ((L:ℝ)/R)^3))
  have hs : ∑' j, sieve j ≤ 4 :=
    le_of_tendsto sieve_sum.hasSum.tendsto_sum_nat (Eventually.of_forall sieve_total)
  refine (hasSum_le (thermal_tr L hr) ht hu).trans ?_
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1000*((L:ℝ)/R)^3)
  linarith only [hh,zero_density L hr hl]

theorem low_density (hr : 0 < R) (hk : k ∈ low L R) :
    green k ≤ 2 * R^2 * density R k := by
  have ht := mul_pos (sq_pos_of_pos hr) (mass_pos k)
  have hu := (abs_le.mp (Real.abs_exp_sub_one_le
    (show |R^2 * delta k| ≤ 1 by rw [abs_of_pos ht]; exact (mem_filter.mp hk).2))).2
  rw [abs_of_pos ht] at hu
  rw [green,density,← div_eq_mul_inv,← one_div,
    div_le_div_iff₀ (mass_pos k) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))]
  linarith only [hu]

theorem low_mass (L : ℕ) [NeZero L] (hr : 0 < R) (hl : R ≤ L) :
    ∑ k ∈ low L R, green k ≤ 8002 * ((L^3:ℕ):ℝ) / R := by
  refine (sum_le_sum (fun k hk => low_density hr hk)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun k _ _ => (density_pos hr k).le)).trans (density_sum L hr hl)) (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

end Sweep.Current
