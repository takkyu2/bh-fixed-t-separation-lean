module

public import Sweep.MissedProbe

/-! # Power saving in the distance scale with independent auxiliary marks -/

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
theorem risk_decreases (D : Switches ι α) (hr : η ≤ r) (s : α → Site L) (Q m F : ℕ) :
    openingRisk D r s Q m F ≤ openingRisk D η s Q m F := by
  refine add_le_add ((fair ι).law.event_mono ?_)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _))) (by positivity))
  rintro c _ ⟨P,hb,ho,h⟩
  refine ⟨P,hb,ho,h.imp_left ?_⟩
  rintro ⟨hh,ht⟩
  refine ⟨hh,fun ⟨h₁,h₂⟩ => ht ⟨h₁.trans ?_,h₂⟩⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

omit [NeZero L] in
theorem Allowance.return_bound (h : Allowance W Q J m t n k R δ η κ L)
    (hp : 0 < r) (hh : 1 ≤ H) (hr : (H:ℝ) ≤ r * (L:ℝ)^3) (hn : N ≤ n) :
    Bound W (returnFee L Q N H r * H) 13 := by
  have h₀ := Bound.zero zero_le_one le_rfl W
  have h₁ := Bound.one (by norm_num : (0:ℝ) ≤ 80) (show 80 ≤ W by linarith only [h.big])
  have h₂ := Bound.one (by norm_num : (0:ℝ) ≤ 512128) (show 512128 ≤ W by linarith only [h.big])
  have h₃ := Bound.one (Nat.cast_nonneg _) h.boxes
  have h₄ := Bound.one (Nat.cast_nonneg N) ((Nat.cast_le.mpr hn).trans h.levels)
  have h₅ := h₂.mul (h₃.raise 3)
  have he : Bound W (entranceCost Q) 10 := ((h₁.mul h₃).raise 3).mul h₅
  have hu := (he.mul (h₄.add h₀ h.small)).add h₅ h.small
  have ht : (0:ℝ) < H := by exact_mod_cast hh
  refine ⟨mul_nonneg (returnFee_nonneg _ _ _ _ hp.le) ht.le,le_trans ?_ hu.2⟩
  rw [returnFee,add_mul,mul_right_comm _ _ (H:ℝ),div_mul_cancel₀ _ ht.ne']
  refine add_le_add le_rfl ?_
  rw [div_div,mul_comm ((L:ℝ)^3) r]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq
    (div_mul_cancel₀ _ (ht.trans_le hr).ne')

theorem small_miss (ha : 350000 ≤ A) (hn : (Fintype.card α:ℝ) ≤ A)
    (hΛ : 0 ≤ Λ) (ht : Bound A (A^18*Λ) 0) :
    2*48019^2*(Fintype.card α:ℝ)^5*Λ ≤ 1 := by
  have h₁ := Bound.one (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ A by linarith)
  have h₂ := Bound.one (by norm_num : (0:ℝ) ≤ 48019) (show 48019 ≤ A by linarith)
  have h₃ := Bound.one (Nat.cast_nonneg _) hn
  exact absorb (by linarith) ((h₁.mul (h₂.raise 2)).mul (h₃.raise 5)) ht (by decide) hΛ

end Mott.Wind.Resolvent
