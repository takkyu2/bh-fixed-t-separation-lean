module

public import Sweep.BeadMiss
public import Sweep.FoldBudget

/-! # Uniform control of the retained label fraction at a logarithmic cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


namespace Range
variable (g : Range L H Q m)
include g



theorem ample_count {z : ℕ} (hz : 0 < z) (ht : z^2 ≤ H) :
    (z:ℝ) ≤ (((L^3 / z:ℕ):ℝ)+1) * coarse L H := by
  have hn : L^3 ≤ (L^3 / z + 1)*z := (Nat.lt_mul_div_succ (L^3) hz).le.trans_eq (mul_comm _ _)
  have ha : (L:ℝ)^3 ≤ (((L^3 / z:ℕ):ℝ)+1)*z := by exact_mod_cast hn
  have hb : (z:ℝ)^2 ≤ H := by exact_mod_cast ht
  rw [coarse,← mul_div_assoc,le_div_iff₀ g.volume]
  refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm (z:ℝ),mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

variable [NeZero L]

theorem short_count (hq : Crowded s Q) {z : ℕ} (hz : 0 < z) (ht : z^2 ≤ H) :
    Fintype.card α * coarse L H * ((L^2:ℕ):ℝ) ≤ ((L^3:ℕ):ℝ)*(z:ℝ)⁻¹ := by
  have hp : (z:ℝ) ≤ H := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) z).trans ht
  have hh := (g.count hq le_rfl).mul (g.coarse_size le_rfl)
  have hc : Fintype.card α * coarse L H ≤ (H:ℝ)^2 := by
    simpa [Window.Units.Size] using hh.2
  have hd : (H:ℝ)^2 * z ≤ L :=
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
      (by rw [← pow_succ]; exact (pow_le_pow_right₀ g.one (by decide : 3 ≤ 2400)).trans g.space)
  rw [Nat.cast_pow,Nat.cast_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm,
    pow_succ _ 2,mul_comm ((L:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hd) (sq_nonneg _)

theorem sample_deviation (hq : Crowded s Q) {z : ℕ} (hz : 0 < z) (ht : z^2 ≤ H)
    {p : ℕ} (hp : p = L^3) {f : Perm α} {Z : Fin p ↪ α} {σ : Wiring p}
    (h : SectionOf f σ Z) (t : ℝ) :
    (g.sample α).law.eval (fun y => Bead.error f Z t (marks y)) ≤
      Bead.deviation (L^2) (L^3/z) t σ + 3*(L:ℝ)^3*(z:ℝ)⁻¹ := by
  have hh := Bead.error_mean (r := coarse L H) (g.sample α) (fun _ => rfl) g.pins_pos.le h
    (Nat.cast_pos.mpr hz) (g.ample_count hz ht) (L^2) t
  refine hh.trans (add_le_add le_rfl ?_)
  have hc := g.short_count hq hz ht
  simp only [hp,Nat.cast_pow] at hc ⊢
  linarith only [hc]

end Range

end Window

end Mott.Wind.Resolvent
