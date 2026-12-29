module

public import Sweep.JointQuality
public import Mott.ScaleValues

/-! # Rates at the four-dimensional scale and the price of a radial crossing -/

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


theorem short_rings : Bands ℓ (90*u) (z^75) := by
  refine ⟨le_trans (by omega) h.small_depth,h.radix.wide,h.pad,?_,?_⟩
  · rw [h.cap]
    exact Nat.pow_le_pow_right h.pos (by decide)
  rw [h.level]
  exact h.radix.charge u (by have := h.radix.size; omega)

theorem enough_shells : 8*(z^75+1) ≤ z^76 := by
  have hp : 0 < z^75 := pow_pos h.pos _
  have hh := Nat.mul_le_mul_right (z^75) h.ten
  rw [show z^76 = z*z^75 from pow_succ' _ _]
  omega

theorem time_fits (hκ : κ+1 ≤ z) : κ+1 ≤ ℓ.b^(90*u) := by
  rw [h.power]
  exact hκ.trans (by simpa using Nat.pow_le_pow_right h.pos (by decide : 1 ≤ 90))

include e
theorem cell_paid : ℓ.cost*2 ≤ (↑(z^75:ℕ):ℝ)*(1/(z:ℝ)^36)^2 := by
  have hp := h.realpos
  have he : (↑(z^75:ℕ):ℝ)*(1/(z:ℝ)^36)^2 = (z:ℝ)^3 := by
    rw [Nat.cast_pow,div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
      div_eq_iff (by positivity),← pow_add]
  rw [he]
  calc
    _ ≤ (z:ℝ) * z := mul_le_mul e.travel (by linarith only [h.large]) zero_le_two hp.le
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.one (by decide)

omit h in
theorem cell_error_rate : ε^3 ≤ 1/1024 :=
  (pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num)) (by decide : 3 ≠ 0)).trans e.tiny

theorem cell_unweighted :
    upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^3) ≤ 1/(z:ℝ)^2000 :=
  h.root_error (pow_nonneg e.grant.le _) ((cell_error_rate e).trans (by norm_num))
    zero_le_one (one_le_pow₀ h.origin)

theorem cell_price_le :
    ℓ.price (D*(L:ℝ)^2) (ε^3) ≤ 2*(1/(z:ℝ)^2000) := by
  have ht : D*(L:ℝ)^2 ≤ (L:ℝ)^3 := by
    rw [pow_succ' (L:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (e.cost.trans h.ratio) (sq_nonneg _)
  rw [Layout.price,two_mul]
  exact add_le_add (h.root_error (pow_nonneg e.grant.le _)
    ((cell_error_rate e).trans (by norm_num)) (mul_nonneg e.fee.le (sq_nonneg _)) ht) (h.tax_le e.cost)

theorem cell_chain (hk : 2*u ≤ k) :
    ℓ.risk k (D*(L:ℝ)^2) (ε^3) ≤ 1/(z:ℝ)^1999 := by
  rw [Layout.risk]
  have hh := h.local_error (pow_nonneg e.grant.le _) ((cell_error_rate e).trans (by norm_num)) hk
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (6:ℝ) ≤ z)
    (by decide : 1999 < 2000))
  linarith only [hh,h.cell_price_le e]

theorem cell_noise_le : ℓ.noise (90*u) (z^76) (ε^3) ≤ 1/(z:ℝ)^1400 := by
  let a := upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^3)
  have hh := h.local_error (pow_nonneg e.grant.le _) ((cell_error_rate e).trans (by norm_num))
    (by omega : 2*u ≤ 90*u)
  have ha : a ≤ 1/(z:ℝ)^2000 := h.cell_unweighted e
  have he : a + 2*1*(ε^3)^(2^(90*u)) ≤ 1/(z:ℝ)^1999 := by
    refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (3:ℝ) ≤ z)
      (by decide : 1999 < 2000))
    linarith only [ha,hh]
  have hp := small_mul h.one (Nat.cast_nonneg _) h.bulk_le he (by decide : 507+1401 ≤ 1999)
  have hb := ha.trans (small_weaken h.one (by decide : 1401 ≤ 2000))
  refine (add_le_add hb hp).trans ?_
  rw [← two_mul]
  exact small_sum h.one (by linarith only [h.large]) (by decide)

theorem cell_arcs :
    1/(z:ℝ)^36 + ℓ.noise (90*u) (z^76) (ε^3) +
      ℓ.bulk (90*u) (z^76) / (ℓ.sideAt (204*u):ℝ)^3 +
      ℓ.factor (212*u) (204*u) * (ℓ.fringe (90*u) (z^76) +
        ℓ.bulk (90*u) (z^76) * ℓ.risk (90*u) (D*(L:ℝ)^2) (ε^3)) +
      ℓ.factor (212*u) (204*u) * (1/(z:ℝ)^60) ≤ 1/(z:ℝ)^30 := by
  rw [h.factor,mul_add]
  have ha := small_weaken h.one (by decide : 31 ≤ 36)
  have hb := (h.cell_noise_le e).trans (small_weaken h.one (by decide : 31 ≤ 1400))
  have hc := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl h.fringe_le
    (by decide : 24+31 ≤ 2000)
  have hd := small_mul h.one (Nat.cast_nonneg _) h.bulk_le
    (h.cell_chain e (by omega : 2*u ≤ 90*u)) (by decide : 507+55 ≤ 1999)
  have he := small_mul h.one (by positivity : 0 ≤ (z:ℝ)^24) le_rfl hd
    (by decide : 24+31 ≤ 55)
  have hf := small_product h.one (le_refl ((z:ℝ)^24)) (by decide : 24+31 ≤ 60)
  refine le_trans ?_ (small_sum h.one (by linarith only [h.large] : (6:ℝ) ≤ z)
    (by decide : 30 < 31))
  refine (add_le_add (add_le_add (add_le_add (add_le_add ha hb) h.neighbors)
    (add_le_add hc he)) hf).trans_eq ?_
  ring


end Climb
end Atlas
end Mott
