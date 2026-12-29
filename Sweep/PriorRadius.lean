module

public import Sweep.MiddleTrace

/-! # Use a fixed observation radius before the thermodynamic limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Atlas
set_option synthInstance.maxSize 512


open BoxGrid
open Marked
variable {H N M κ g u z u₀ z₀ L L₀ d d₀ : ℕ} {ℓ : Layout H}
  {D ε r : ℝ} {hd : 210*g*u ≤ d} {hd₀ : 210*g*u₀ ≤ d₀}
set_option exponentiation.threshold 4096

namespace Climb
variable (h₀ : Climb (ℓ.resize hd₀) g u₀ z₀ L₀)
  (h : Climb (ℓ.resize hd) g u z L) (hz : z₀ ≤ z)
  (e : ClimbExtra (ℓ.resize hd) 0 M z D ε r)
include h₀ h hz

theorem levels : u₀ ≤ u := by
  apply (pow_le_pow_iff_right₀ h.radix.base).mp
  exact h₀.level.symm.le.trans (hz.trans h.level.le)

theorem prior_rings : Bands (ℓ.resize hd) (90*u₀) (z₀^75) := by
  refine ⟨(Nat.mul_le_mul_left 90 (levels h₀ h hz)).trans h.short_rings.height,
    h.radix.wide,h.pad,(Nat.pow_le_pow_left hz _).trans h.short_rings.size,h₀.short_rings.rate⟩

omit h in
theorem discounts (j : ℕ) : 1/(z:ℝ)^j ≤ 1/(z₀:ℝ)^j :=
  one_div_le_one_div_of_le (pow_pos h₀.realpos j) (pow_le_pow_left₀ h₀.realpos.le
    (Nat.cast_le.mpr hz) j)

theorem prior_fringe :
    (ℓ.resize hd).fringe (90*u₀) (z₀^76) ≤ 1/(z₀:ℝ)^2000 := by
  refine le_trans ?_ (h.fringe_le.trans (discounts h₀ hz 2000))
  unfold Layout.fringe radius span
  have hu := levels h₀ h hz
  have hp := ℓ.base_pos
  have hp' : 0 < (ℓ.resize hd).b := hp
  gcongr

include e

theorem prior_risk :
    (ℓ.resize hd).risk (90*u₀) (D*(L:ℝ)^2) (ε^3) ≤ 1/(z₀:ℝ)^1999 := by
  have hp := h₀.local_error (pow_nonneg e.grant.le _)
    ((cell_error_rate e).trans (by norm_num)) (by omega : 2*u₀ ≤ 90*u₀)
  have hh := (h.cell_price_le e).trans
    (mul_le_mul_of_nonneg_left (discounts h₀ hz 2000) zero_le_two)
  rw [Layout.risk]
  refine le_trans ?_ (small_sum h₀.one (by linarith only [h₀.large] : (6:ℝ) ≤ z₀)
    (by decide : 1999 < 2000))
  linarith only [hh,hp]

theorem prior_noise : (ℓ.resize hd).noise (90*u₀) (z₀^76) (ε^3) ≤ 1/(z₀:ℝ)^1400 := by
  have hh := h₀.local_error (pow_nonneg e.grant.le _) ((cell_error_rate e).trans (by norm_num))
    (by omega : 2*u₀ ≤ 90*u₀)
  let a := upperLoss ℓ.b d (210*g*u) 1 (ε^3)
  have ha : a ≤ 1/(z₀:ℝ)^2000 := (h.cell_unweighted e).trans (discounts h₀ hz 2000)
  have he : a + 2*1*(ε^3)^(2^(90*u₀)) ≤ 1/(z₀:ℝ)^1999 := by
    refine le_trans ?_ (small_sum h₀.one (by linarith only [h₀.large] : (3:ℝ) ≤ z₀)
      (by decide : 1999 < 2000))
    linarith only [ha,hh]
  have hp := small_mul h₀.one (Nat.cast_nonneg _) h₀.bulk_le he (by decide : 507+1401 ≤ 1999)
  have hb := ha.trans (small_weaken h₀.one (by decide : 1401 ≤ 2000))
  refine (add_le_add hb hp).trans ?_
  rw [← two_mul]
  exact small_sum h₀.one (by linarith only [h₀.large]) (by decide)

end Climb
end Mott.Atlas

