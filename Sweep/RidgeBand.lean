module

public import Sweep.RidgeScale

/-! # Spatial trace decay on an arbitrary subset of one time band -/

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

theorem Compare.dyadic (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (f : Site L → ℝ) (i : Axis) {z : ℕ} (hz : 1 ≤ z)
    {S : Finset ℕ} (hS : ∀ n ∈ S, z^32 ≤ n ∧ n ≤ (2*z)^32 ∧ n ≤ window Q L) :
    (∑ n ∈ S, |rooted K ((f ∘ s)*q₃ i) (n-1)|) ≤
      decayFactor Q D * price s q₃ Q D f / z := by
  have h₁ : 0 < (z:ℝ) := Nat.cast_pos.mpr hz
  have hf := heatFactor_pos Q
  have hp := price_pos s q₃ Q D f
  have hb := hc.batch hk hs hd f i
    (by positivity : 0 < (z:ℝ)^15) (by positivity : 0 < (z:ℝ)^17)
    (by positivity : 0 ≤ heatFactor Q / (z:ℝ)^48) (one_le_pow₀ (n := 6) hz)
    (pow_le_pow_right₀ hz (by decide : 6 ≤ 18))
    (fun n hn => ⟨(band_length hz (hS n hn).1).1,(hS n hn).2.2,(hS n hn).2.1⟩)
    (fun n hn k hk' => hc.peak_band hk hz ((hS n hn).1.trans (hS n hn).2.2)
      ((hS n hn).1.trans hk'))
  have he := band_choice (M := 2^32) (G := spaceCost Q D)
    (show (1:ℝ) ≤ z by exact_mod_cast hz) hf
  rw [mul_pow (2:ℕ) z] at hb
  push_cast at hb
  rw [show (2:ℝ)^32 = 4294967296 by norm_num] at he
  have ht := hb.trans (mul_le_mul_of_nonneg_right he hp)
  rw [le_div_iff₀ h₁]
  apply le_of_mul_le_mul_right _ (pow_pos h₁ 37)
  rw [mul_assoc (∑ _ ∈ _, _),sum_mul]
  refine le_trans (sum_le_sum fun n hn => ?_) (ht.trans_eq (by unfold decayFactor; ring))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((show (z:ℝ) * z^37 = (z:ℝ)^32 * z^6 by ring).trans_le
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hS n hn).1) (by positivity))) (abs_nonneg _)

end Sweep.Chain
