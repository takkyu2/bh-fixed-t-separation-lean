module

public import Sweep.PriorRadius

/-! # A uniform intermediate-mass estimate for two simultaneous spatial scales -/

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

omit h hz in
theorem prior_load :
    loadFee (radius (ℓ.resize hd₀) (90*u₀) (z₀^76)) (z₀^600) ((z₀:ℝ)^4) *
      (33*coverCost ℓ.b) ≤ 1/(z₀:ℝ)^2 := by
  have hb : (ℓ.resize hd₀).bulk (90*u₀) (z₀^76) / (z₀:ℝ)^600 ≤ 1/(z₀:ℝ)^4 := by
    rw [← mul_one_div]
    exact small_product h₀.one h₀.bulk_le (by decide)
  have hc : 33 * coverCost ℓ.b ≤ 33 * (z₀:ℝ) :=
    mul_le_mul_of_nonneg_left h₀.cover (by norm_num)
  have hh : loadFee (radius (ℓ.resize hd₀) (90*u₀) (z₀^76)) (z₀^600) ((z₀:ℝ)^4) ≤
      2*(1/(z₀:ℝ)^4) := by
    rw [two_mul (1/(z₀:ℝ)^4),loadFee,Nat.cast_pow z₀]
    exact add_le_add_left hb _
  refine (mul_le_mul hh hc (mul_nonneg (by norm_num) (coverCost_pos ℓ.base_pos).le)
    (by positivity)).trans ?_
  have he : 66*(z₀:ℝ) ≤ (z₀:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₀.large]) h₀.realpos.le
  rw [show 2*(1/(z₀:ℝ)^4)*(33*z₀) = 66*(z₀:ℝ)*(1/(z₀:ℝ)^4) by ring]
  exact small_product h₀.one he (by decide)

include e

theorem prior_exposure :
    (z₀:ℝ)^4 * (1/(z₀:ℝ)^36 + (ℓ.resize hd).noise (90*u₀) (z₀^76) (ε^3) +
      ((ℓ.resize hd).fringe (90*u₀) (z₀^76) +
       (ℓ.resize hd).bulk (90*u₀) (z₀^76) * (ℓ.resize hd).risk (90*u₀) (D*(L:ℝ)^2) (ε^3))) ≤
      1/(z₀:ℝ)^2 := by
  have ha := small_weaken h₀.one (by decide : 7 ≤ 36)
  have hb := (prior_noise h₀ h hz e).trans (small_weaken h₀.one (by decide : 7 ≤ 1400))
  have hc := (prior_fringe h₀ h hz).trans (small_weaken h₀.one (by decide : 7 ≤ 2000))
  have hd' := small_mul h₀.one (Nat.cast_nonneg _) h₀.bulk_le (prior_risk h₀ h hz e)
    (by decide : 507+7 ≤ 1999)
  change (ℓ.resize hd).bulk _ _ * _ ≤ _ at hd'
  refine small_mul h₀.one (by positivity) le_rfl ?_ (by decide : 4+2 ≤ 6)
  refine le_trans ?_ (small_sum h₀.one (by linarith only [h₀.large] : (4:ℝ) ≤ z₀)
    (by decide : 6 < 7))
  linarith only [ha,hb,hc,hd']

omit h₀ hz in
theorem traces_small {p k : ℕ} (hp : 0 < p) (hp' : p ≤ z) (hk : 0 < k)
    (hk' : k^p * L ≤ (L^3)^p) (hκ : κ+1 ≤ z) :
    (↑(2*(κ+1)^2*rush (ℓ.resize hd) N M k:ℕ):ℝ) / (ℓ.resize hd).space ≤ 1/(z:ℝ)^60 := by
  apply (fun hh => (h.pay_copies hκ hh).2)
  apply (h.dense_cuts e).paid hk
  have he : 2^(z^70*p) ≤ L :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.mul_le_mul_left (z^70) hp').trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right h.pos (by decide : 71 ≤ 208)))).trans h.low
  apply le_of_pow_le_pow_left₀ hp.ne' (Nat.zero_le _)
  rw [mul_pow,← pow_mul]
  exact (Nat.mul_le_mul_left _ he).trans hk'

end Climb
end Mott.Atlas

