module

public import Sweep.ParcelScope

/-! # Paying for the neighborhood of a forced or sampled mark -/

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


theorem radius_le : radius ℓ (2*g*v) (x^expn g) ≤ x^(2*expn g) := by
  have ht : 4 ≤ x := by have := h.large; omega
  have hm := h.tile
  have hs := h.extra (expn g)
  rw [radius,span,h.power]
  calc
    _ ≤ x*(x*x^(2*g))*x^(expn g+1) := by gcongr
    _ = x^(1+(1+2*g)+(expn g+1)) := by rw [pow_add x (1+_),pow_add x 1,pow_add x 1,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right h.pos (by have := h.growth; have := h.ten; omega)

theorem spread_le : (2*radius ℓ (2*g*v) (x^expn g)+1)^3 ≤ x^(7*expn g) := by
  have ht : 3 ≤ x := by have := h.large; omega
  have he : 2*radius ℓ (2*g*v) (x^expn g)+1 ≤ x^(2*expn g+1) := by
    rw [pow_succ]
    have hp := pow_pos h.pos (2*expn g)
    nlinarith only [h.radius_le,hp,Nat.mul_le_mul_left (x^(2*expn g)) ht]
  exact (Nat.pow_le_pow_left he 3).trans (by
    rw [← pow_mul]; exact Nat.pow_le_pow_right h.pos (by have := h.ten; omega))

theorem bulk_le : ℓ.bulk (2*g*v) (x^expn g) ≤ (x:ℝ)^(7*expn g) := by
  unfold Layout.bulk
  exact_mod_cast h.spread_le

theorem pins_le (hm : m ≤ x) (ht : M+1 ≤ x) :
    capPins ℓ M m ≤ x^(630*g+6) := by
  have hs : 2 ≤ x := by have := h.large; omega
  have hh := h.tile
  rw [capPins,h.count,h.power]
  calc
    _ ≤ x * (x * (x * x^3 * (x^(210*g))^3)) := by gcongr
    _ = _ := by ring

theorem thin : (x:ℝ)^(700*g) * (1/(x:ℝ)^(10*expn g)) ≤ 1/(x:ℝ)^(8*expn g) :=
  small_product h.one le_rfl (by have := h.growth; omega)

theorem mark_local {μ : ℝ} (hc : C ≤ x) :
    (choosePlan g v x μ).localFee ℓ C * (x:ℝ)^(700*g) ≤ 1/(x:ℝ) := by
  have he : 2*ℓ.bulk (2*g*v) (x^expn g)*C ≤ (x:ℝ)^(7*expn g+2) := by
    have ht : (2:ℝ) ≤ x := by linarith only [h.huge]
    have hh : (C:ℝ) ≤ x := Nat.cast_le.mpr hc
    calc
      _ ≤ (x:ℝ)*x^(7*expn g)*x := by have := h.bulk_le; have : 0 ≤ ℓ.bulk (2*g*v) (x^expn g) := Nat.cast_nonneg _; gcongr
      _ = _ := by ring
  have hh := small_mul h.one (by unfold Layout.bulk; positivity) he h.thin
    (show 7*expn g+2+1 ≤ 8*expn g by have := h.ten; omega)
  rw [pow_one] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [Plan.localFee,vicinity,Plan.rad,choosePlan,Layout.bulk]
  ring

theorem fringe_le :
    ℓ.fringe (2*g*v) (x^expn g) ≤ 1/(x:ℝ) := by
  have hx := h.realpos
  have hw : (x:ℝ)^(20*expn g) ≤ ℓ.sideAt ℓ.d := by exact_mod_cast h.width
  have hr : (radius ℓ (2*g*v) (x^expn g):ℝ) ≤ (x:ℝ)^(2*expn g) := by exact_mod_cast h.radius_le
  have hs : (6:ℝ) ≤ x := by linarith only [h.huge]
  rw [Layout.fringe,div_le_div_iff₀ (by have := ℓ.side_pos ℓ.d; positivity) hx,one_mul]
  calc
    _ ≤ (x:ℝ)*x^(2*expn g)*x := by gcongr
    _ = (x:ℝ)^(2*expn g+2) := by ring
    _ ≤ _ := (pow_le_pow_right₀ h.one (by have := h.ten; omega)).trans hw

end Tower

end Mott.Profile
