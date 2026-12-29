module

public import Sweep.ParcelFunds

/-! # Local and global hole costs at the selected observation height -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}

namespace Tower
variable (h : Tower ℓ g v x)
include h


theorem root_decay {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t^(2^(2*g*v)) ≤ 1/(x:ℝ)^(10*expn g) := by
  have he : (2:ℕ)^(2*g*v) = x^2 := by rw [h.binary,← pow_mul]; congr 1; ring
  have hx := h.realpos
  rw [he]
  exact halve_pow ht hu (by positivity) (by exact_mod_cast poly_at_height h.pos h.amount le_rfl)

theorem combine_cost {t y : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hy : y ≤ 1/(x:ℝ)^(10*expn g)) :
    ℓ.bulk (2*g*v) (x^expn g) * (y+2*1*t^(2^(2*g*v))) ≤ 3*(1/(x:ℝ)^2) := by
  have hn : 0 ≤ ℓ.bulk (2*g*v) (x^expn g) := Nat.cast_nonneg _
  have hx : 7*expn g+2 ≤ 10*expn g := by have := h.ten; omega
  linarith only [small_mul h.one hn h.bulk_le hy hx,small_mul h.one hn h.bulk_le
    (h.root_decay ht hu) hx]

theorem noise_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hr : upperLoss ℓ.b ℓ.d ℓ.n 1 t ≤ 1/(x:ℝ)^(10*expn g)) :
    ℓ.noise (2*g*v) (x^expn g) t ≤ 1/(x:ℝ) := by
  have hs := h.combine_cost ht hu hr
  have hw := hr.trans (small_weaken h.one (show 2 ≤ 10*expn g by have := h.ten; omega))
  have hh := small_sum h.one (by linarith only [h.huge] : (4:ℝ) ≤ x) (by decide : 1 < 2)
  rw [pow_one] at hh
  unfold Layout.bulk at hs
  unfold Layout.noise
  dsimp only
  linarith only [hs,hw,hh]

theorem haze_le {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hr : D ≤ 2*(1/(x:ℝ)^(10*expn g))) :
    ℓ.bulk (2*g*v) (x^expn g) * (D + 4*t^(2^(2*g*v))) ≤ 1/(x:ℝ) := by
  have he := h.combine_cost ht hu (show D/2 ≤ 1/(x:ℝ)^(10*expn g) by linarith)
  have hh := small_sum h.one (by linarith only [h.huge] : (6:ℝ) ≤ x) (by decide : 1 < 2)
  rw [pow_one] at hh
  linarith only [he,hh]

theorem covered {s : ℕ} (hk : x^(10*expn g) ≤ s) :
    ℓ.bulk (2*g*v) (x^expn g)/s ≤ 1/(x:ℝ) := by
  have hp := h.realpos
  have hb : (x:ℝ)^(10*expn g) ≤ s := by exact_mod_cast hk
  rw [div_le_div_iff₀ ((pow_pos hp _).trans_le hb) hp,one_mul]
  calc
    _ ≤ (x:ℝ)^(7*expn g)*x := mul_le_mul_of_nonneg_right h.bulk_le hp.le
    _ ≤ _ := by rw [← pow_succ]; exact (pow_le_pow_right₀ h.one (by have := h.ten; omega)).trans hb

end Tower

end Mott.Profile
