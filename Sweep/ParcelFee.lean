module

public import Sweep.ParcelNoise

/-! # One volume-independent coefficient for both spatial comparisons -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


def coefficient (m M C : ℕ) :=
  150 * (4*(1 + 3 + 2*slack m M 1) + (4+2+1)*5 + 1) + 1800*C

theorem coefficient_pos (m M C : ℕ) : 0 < coefficient m M C := by
  unfold coefficient slack; positivity

namespace Tower
variable (h : Tower ℓ g v x) (e : Prepared ℓ g x m M C a μ ν ε)
include h e

set_option maxHeartbeats 900000 in
theorem pay {w : ℝ} (ht : 0 ≤ ε^3) (hu : ε^3 ≤ 1/2)
    (hr : upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^3) ≤ 1/(x:ℝ)^(10*expn g))
    (hw : w ≤ 2*(1/(x:ℝ)^(10*expn g))) :
    (choosePlan g v x μ).bound ℓ m M C a ε (w + 4*(ε^3)^(2^(2*g*v))) ≤
      coefficient m M C * μ := by
  have hn := (h.noise_le ht hu hr).trans e.fee
  have hh := (h.haze_le ht hu hw).trans e.fee
  have hf := h.fringe_le.trans e.fee
  have hx := (h.unit_le e).trans e.fee
  have hm := (h.mark_local (μ := μ) e.clip).trans e.fee
  have ha := (h.atom_le e).trans e.fee
  have he : slack m M μ = slack m M 1 * μ := by unfold slack; ring
  have hc : 0 ≤ (C:ℝ) := Nat.cast_nonneg _
  simp only [Plan.bound,Plan.base,tariff,rateCost,fixedCost,choosePlan,coefficient,he] at hm ⊢
  linarith only [hn,hx,hm,ha,mul_le_mul_of_nonneg_left hf hc,mul_le_mul_of_nonneg_left hh hc]

omit e in
theorem space {i : ℕ} (hi : x^(10*expn g) ≤ ℓ.sideAt i) :
    1/(ℓ.sideAt i:ℝ)^3 ≤ (choosePlan g v x μ).η := by
  have hx := h.realpos
  refine one_div_le_one_div_of_le (show 0 < (x:ℝ)^(10*expn g) from pow_pos hx _) ?_
  exact (show (x:ℝ)^(10*expn g) ≤ ℓ.sideAt i by exact_mod_cast hi).trans
    (le_self_pow₀ (Nat.one_le_cast.mpr (ℓ.side_pos _)) (by decide))

end Tower

end Mott.Profile
