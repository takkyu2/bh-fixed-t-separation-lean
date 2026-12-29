module

public import Sweep.MarginCore

/-! # Uniform comparison of centered grand ensembles with different side lengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}

variable (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (H' : Dilute (cubicGraph M) K n m (cubicRates M r) t)
  (hh : |h| ≤ 1/8) (hh' : |h'| ≤ 1/8)
  (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
  (hz' : chargeMean (cubicGraph M) K n m (cubicRates M r) t h' = 0)
  (hf : ∀ a, f a ∈ Set.Icc (0:ℝ) 1)


def margin (m : ℕ) (β : ℝ) :=
  1 + β * (2 * ((m+1:ℕ):ℝ) / compression m β)

theorem margin_one (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 1 ≤ margin m β := by
  have := compression_pos m β
  exact le_add_of_nonneg_right (by positivity)

include hh hh' hz hz' hf in
theorem read_compare (hd : width R ≤ width J) (hj : width J ≤ L)
    (hj' : width J ≤ M) (hk : 2 ≤ K) (cal : Calendar τ m d) :
    |(grand H h).eval (meanOn (hd.trans hj) hk cal f 0) -
      (grand H' h').eval (meanOn (hd.trans hj') hk cal f 0)| ≤
        2 * (margin m (elapsed n m t) * pairSlack m R J) := by
  have hb : 0 ≤ elapsed n m t := le_trans (by norm_num) H.beta
  have h₁ := margin_one m hb
  have h₂ := mul_le_mul_of_nonneg_left (potential_gap H H' hj hj' hh hh' hz hz') hb
  rw [← mul_assoc] at h₂
  have h₃ : elapsed n m t * |h-h'| ≤ margin m (elapsed n m t) * Real.exp (-(J:ℝ)) :=
    h₂.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)
  have h₄ : elapsed n m t * |h'-h'| ≤ margin m (elapsed n m t) * Real.exp (-(J:ℝ)) := by
    rw [sub_self,abs_zero,mul_zero]
    exact mul_nonneg (zero_le_one.trans h₁) (Real.exp_pos _).le
  have ha := read_grand H hh hh' hf hd hj hk cal 0 h₁ h₃
  have he := read_grand H' hh' hh' hf hd hj' hk cal 0 h₁ h₄
  rw [abs_sub_comm] at he
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ha he)

end Mott.Spatial
