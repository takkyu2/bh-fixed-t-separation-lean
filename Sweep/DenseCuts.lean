module

public import Sweep.StackScale

/-! # Paying for all copies of the two reservoirs before taking the volume limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ} {κ : ℕ}

set_option exponentiation.threshold 4096
namespace Climb
variable (h : Climb ℓ g u z L)
include h
variable (e : ClimbExtra ℓ N M z D ε r)


include e

theorem dense_shadow :
    (rush ℓ N M 1:ℝ) * coverCost ℓ.b ≤ 1/(z:ℝ)^64 * 2^(z^70) := by
  have hp := h.realpos
  have hb : (rush ℓ N M 1:ℝ) ≤ (z:ℝ)^(7+630*g) := by exact_mod_cast h.rush_bound e
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (z:ℝ)^(7+630*g) * z * z^64 := mul_le_mul_of_nonneg_right
      (mul_le_mul hb h.cover (coverCost_pos ℓ.base_pos).le (by positivity)) (by positivity)
    _ = (z:ℝ)^(72+630*g) := by ring
    _ ≤ _ := h.polynomial (by omega) (by decide)

theorem dense_cuts :
    Cuts ℓ N M (L^3) (212*u) (204*u) (z^60) (z^70) (z^160) (coverCost ℓ.b)
      (1/(z:ℝ)^30) (1/(z:ℝ)^64) (2^(z^206)) (2^(z^71)) (2^(z^160)) := by
  have hp := h.pos
  exact ⟨h.mass,coverCost_pos ℓ.base_pos,by positivity,h.fits (by decide) (by decide),
    h.fits (by decide) (by decide),
    pow_le_pow_right₀ (by norm_num) (h.interval (by decide : 60 ≤ 70)),
    pow_le_pow_right₀ (by norm_num) ((h.interval (by decide : 60 ≤ 160)).trans
      (Nat.pow_le_pow_right hp (by decide))),le_rfl,h.band,h.dense_shadow e⟩


omit e in
theorem pay_copies (hκ : κ+1 ≤ z) {t : ℕ}
    (hh : rush ℓ N M t / ℓ.space ≤ 1/(z:ℝ)^64) :
    2*(rush ℓ N M t / ℓ.space) ≤ 1/(z:ℝ)^60 ∧
    (↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space ≤ 1/(z:ℝ)^60 := by
  have hw : 2*((κ:ℝ)+1)^2 ≤ (z:ℝ)^3 := by
    rw [pow_succ' (z:ℝ) 2]
    exact mul_le_mul (by linarith only [h.large]) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hκ) _) (by positivity) h.realpos.le
  have ha := small_mul h.one (by positivity : 0 ≤ 2*((κ:ℝ)+1)^2) hw hh
    (by decide : 3+60 ≤ 64)
  constructor
  · have hp : 0 ≤ rush ℓ N M t / ℓ.space := div_nonneg (Nat.cast_nonneg _) ℓ.space_pos.le
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right zero_le_two
      (one_le_pow₀ (by simp : (1:ℝ) ≤ κ + 1))) hp).trans ha
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_div_assoc]
  exact ha

theorem cell_poor :
    ℓ.factor (212*u) (204*u) * ℓ.risk (204*u) (D*(L:ℝ)^2) (ε^15) +
      (ε^15)^(2^(204*u)) +
      z * (ℓ.factor (212*u) (204*u) * (1/(z:ℝ)^60)) ≤ 1/(z:ℝ)^30 := by
  rw [h.factor]
  have hp := e.grant
  have hr := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl (h.chain e (by omega :
    2*u ≤ 204*u)) (by decide : 24+31 ≤ 1999)
  have ht := (h.local_error (pow_nonneg e.grant.le _) ((error_rate e).trans (by norm_num)) (by omega : 2*u ≤ 204*u)).trans
    (small_weaken h.one (by decide : 31 ≤ 2000))
  have hu : (z:ℝ) * (z^24 * (1/(z:ℝ)^60)) ≤ 1/(z:ℝ)^31 := by
    rw [← mul_assoc,← pow_succ']
    exact small_product h.one le_rfl (by decide)
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (3:ℝ) ≤ z)
    (by decide : 30 < 31))
  linarith only [hr,ht,hu]


theorem joint_quality (hw : 2048*ℓ.B ≤ H) (hκ : κ+1 ≤ z) :
    JoinedQuality ℓ κ (212*u) (142*u) (204*u) (90*u) (z^76) (z^75) ε (D*(L:ℝ)^2)
      z (1/(z:ℝ)^30) (1/(z:ℝ)^36) (1/(z:ℝ)^60) := by
  have hp := h.pos
  refine ⟨h.strata,hw,by omega,h.small_depth,h.adjacent,h.representative,h.short_rings,
    h.time_fits hκ,h.enough_shells,by positivity,by positivity,h.cell_paid e,?_,?_,
    h.cell_poor e,h.cell_arcs e⟩
  · have he := (pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num))
      (by decide : 4 ≠ 0)).trans e.tiny
    linarith only [he,h.risk_zero e,h.reserve_bound,h.negligible (by decide : 1 ≤ 2000)]
  linarith only [h.risk_zero e,e.tiny,h.negligible (by decide : 1 ≤ 60)]

end Climb
end Atlas
end Mott
