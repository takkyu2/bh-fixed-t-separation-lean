module

public import Sweep.ChainReturn
public import Sweep.ChainSeries

/-! # A return after a single redirected edge has a long diffusive delay -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {L Q t N : ℕ} {R : Matrix X X ℝ} {d : ℝ}

open Mott (separation sep_triangle sep_self)
variable [NeZero L] {s : X → Site L} {b : Site L → X}


def entranceCost (Q : ℕ) := (80*(Q:ℝ))^3 * (512128 * (Q:ℝ)^3)

theorem entrance_pos (Q : ℕ) : 0 ≤ entranceCost Q := by unfold entranceCost; positivity

theorem Compare.half_heat (h : Compare K s b Q) (hk : Markov K)
    (hn : n+1 ≤ window Q L) (x y : X) :
    (Real.sqrt (n+1:ℝ))^3 * (slow K ^ n) x y ≤ entranceCost Q := by
  obtain ⟨r,hr,hl,hu,hv⟩ := radius hn
  have hh : (slow K ^ n) x y ≤ 512128 * (Q:ℝ)^3 / (r:ℝ)^3 := by
    rcases hv with hv|hv
    · refine ((hk.slow_markov.pow n).le_one x y).trans ?_
      have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
      simp only [hv,Nat.cast_one,one_pow,div_one]
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)
    exact h.range_heat hk hr hl (by omega) x y
  rw [Nat.cast_succ] at hu
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 3) hh
    ((hk.slow_markov.pow n).1 x y) (by positivity)).trans_eq ?_
  have : (0:ℝ) < r := by exact_mod_cast hr
  rw [entranceCost,mul_pow]
  field_simp

omit [NeZero L] in
theorem radius_from_source (hw : ∀ i j, K i j ≠ 0 → j ≠ x → separation (s i) (s j) ≤ 1)
    (hh : (slow K ^ n) x y ≠ 0) : separation (s x) (s y) ≤ n := by
  induction n generalizing y with
  | zero =>
    have : x = y := by by_contra he; simp [he] at hh
    rw [this]; exact (sep_self _).le
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply] at hh
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    by_cases hy : y = x
    · rw [hy]; exact (sep_self _).le.trans (Nat.zero_le _)
    by_cases he : z = y
    · exact he ▸ (ih h₁).trans (Nat.le_succ _)
    have hk : K z y ≠ 0 := by by_contra hn; simp [slow,he,hn] at h₂
    exact (sep_triangle _ _ _).trans (Nat.add_le_add (ih h₁) (hw z y hk hy))

end Sweep.Chain
