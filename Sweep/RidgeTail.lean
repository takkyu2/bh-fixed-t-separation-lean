module

public import Sweep.RidgeBand

/-! # Geometric summation of the spatial trace estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

theorem band_tail {C : ℝ} {f : ℕ → ℝ} (hp : 0 ≤ C) {W : ℕ}
    (hh : ∀ z : ℕ, 1 ≤ z → ∀ S : Finset ℕ,
      (∀ n ∈ S, z^32 ≤ n ∧ n ≤ (2*z)^32 ∧ n ≤ W) → ∑ n ∈ S, f n ≤ C / z)
    {z : ℕ} (hz : 1 ≤ z) {S : Finset ℕ} (hS : ∀ n ∈ S, z^32 ≤ n ∧ n ≤ W) :
    ∑ n ∈ S, f n ≤ 2*C / z := by
  suffices ∀ j z : ℕ, 1 ≤ z → ∀ S : Finset ℕ,
      (∀ n ∈ S, z^32 ≤ n ∧ n ≤ W) → (∀ n ∈ S, n ≤ (2^j*z)^32) →
        ∑ n ∈ S, f n ≤ 2*C / z by
    refine this W z hz S hS fun n hn => (hS n hn).2.trans ?_
    have hw : W ≤ 2^W*z := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hz)
    exact hw.trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hz)
      (by decide : (32:ℕ) ≠ 0))
  intro j
  induction j with
  | zero =>
    intro z hz S hS hu
    refine (hh z hz S fun n hn =>
      ⟨(hS n hn).1,(hu n hn).trans (Nat.pow_le_pow_left (by simp; omega) _),(hS n hn).2⟩).trans ?_
    exact div_le_div_of_nonneg_right (by linarith only [hp]) (Nat.cast_nonneg _)
  | succ j ih =>
    intro z hz S hS hu
    rw [← sum_filter_add_sum_filter_not S (fun n => n ≤ (2*z)^32)]
    have h₁ := hh z hz (S.filter (fun n => n ≤ (2*z)^32)) (fun n hn =>
      ⟨(hS n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2,(hS n (mem_filter.mp hn).1).2⟩)
    have h₂ := ih (2*z) (by omega) (S.filter (fun n => ¬n ≤ (2*z)^32))
      (fun n hn => ⟨le_of_not_ge (mem_filter.mp hn).2,(hS n (mem_filter.mp hn).1).2⟩)
      (fun n hn => by simpa only [pow_succ,mul_assoc] using hu n (mem_filter.mp hn).1)
    refine (add_le_add h₁ h₂).trans_eq ?_
    push_cast
    have hpz : (0:ℝ) < z := Nat.cast_pos.mpr hz
    field_simp
    ring

end Sweep.Chain
