module

public import Sweep.ParcelWedge
public import Sweep.TicketResult

/-! # Lower bound on actual two-label probability after the all-integer box limit -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile

theorem gram_distinct (hL : 3 ≤ L) (σ : Perm L) :
    Mott.Tip.gramMass σ ≤ pair σ + 1 / ((L^3:ℕ):ℝ) := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 < ((L^3:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Mott.Tip.gramMass,Mott.tag_eq hn,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  change _ ≤ Mott.pair σ * _ + 1
  linarith only [Mott.pair_nonneg hn σ]

theorem actual_parcel (hv : 0 ≤ v) (hg : 0 < g) {C k b : ℕ} {y δ : ℝ}
    (hL : 3 ≤ L) (h : thermal_lower L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) y δ) :
    (2*y*tail v g (L^2) L - y^2 -
      totalFee b C y δ δ (tail v g k L - tail v g (L^2) L))/2 - 1 / ((L^3:ℕ):ℝ) ≤ P₂ v g L := by
  rw [exchange_time v hg] at h
  unfold thermal_lower at h
  rw [thermal_avg v hg,← tail_eq v hg,← tail_eq v hg] at h
  have hu := avg_mono hv hg.le (gram_distinct hL)
  rw [avg_add,avg_const hv hg.le] at hu
  change _ ≤ avg v g (fun σ : Perm L => pair σ)
  linarith only [hu,h]

theorem parcel_after_volume (hv : 0 ≤ v) (hg : 0 < g) {C k b : ℕ} {y δ x : ℝ}
    (ht : Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 y))
    (hx : Tendsto (tail v g k) atTop (𝓝 x))
    (h : ∀ᶠ L : ℕ in atTop, thermal_lower L C k b g⁻¹ (Mott.beta (2*v/g) g⁻¹) y δ) :
    y^2 ≤ 2*Pminus v g + totalFee b C y δ δ (x-y) := by
  have hh := (fee_continuous b C y δ).continuousAt.tendsto.comp (hx.sub ht)
  have hu := (((((ht.const_mul (2*y)).sub_const (y^2)).sub hh).div_const 2).sub
    (small_volume_term 1))
  have hp := liminf_le_liminf
    (show ∀ᶠ L in atTop, (2*y*tail v g (L^2) L - y^2 -
      totalFee b C y δ δ (tail v g k L - tail v g (L^2) L))/2 - 1 / ((L^3:ℕ):ℝ) ≤ P₂ v g L from by
      filter_upwards [eventually_ge_atTop 3,h] with L hL hh'
      exact actual_parcel hv hg hL hh')
    hu.isBoundedUnder_ge (pair_upper hv hg.le).isCoboundedUnder_ge
  simp only [Function.comp_apply] at hu
  rw [hu.liminf_eq] at hp
  unfold Pminus
  linarith only [hp]

end Sweep
