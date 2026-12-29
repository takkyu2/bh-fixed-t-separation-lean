module

public import Sweep.PacketMean
public import Sweep.MomentPlan

/-! # Charging exceptional low modes to the existing fourth moment error -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J N m t n k F H : ℕ} {η r W δ Z A f X Y R κ Λ : ℝ}
variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}

omit [NeZero L] in
theorem packet_rare (D : Switches ι α) (h : Adequate u L Q m F η)
    (hq : Crowded s Q) (hd : η ≤ r) (hu : r ≤ 1/2)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0) :
    let T := uniformPins α (h.density.trans_le hd) hu
    48018 * worst r (univ : Finset α) * exceptionRate D T r s Q m ≤ 1 := by
  intro T
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  have hz := openingRisk_nn D η s Q m F
  have hm := small_terms h.large (ht.trans h.size) h.density h.weight hz ho h.thin
  have hp := h.density.trans_le hd
  have he := (risk_cost D T (fun _ => rfl) h.density hd hu s Q m F).1.trans hm.base
  have hv : exceptionRate D T r s Q m ≤ exceptionRate D T (r/4096) s Q m := by
    rw [exceptionRate,exceptionRate,Weighted.event_flag,Weighted.event_flag]
    exact Weighted.eval_mono _ fun _ _ => large_outlier D hp _ _ _ _ _
  have hw : 48018 * worst r (univ : Finset α) ≤ (350000 * worst r (univ : Finset α))^2 := by
    by_cases hx : #(univ : Finset α) = 0
    · simp [worst,hx]
    have hd' : (1:ℝ) ≤ #(univ : Finset α) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    have h₀ : (1:ℝ) ≤ worst r (univ : Finset α) := by
      unfold worst
      exact (one_le_mul_of_one_le_of_one_le hd' (le_add_of_nonneg_left (by positivity))).trans
        (le_add_of_nonneg_right (by positivity))
    have h₁ := pow_le_pow_right₀ h₀ (by decide : (1:ℕ) ≤ 2)
    rw [pow_one] at h₁
    linarith only [h₁,h₀]
  exact (mul_le_mul hw hv (Weighted.event_nonneg _ _) (sq_nonneg _)).trans he

end Mott.Wind.Resolvent
