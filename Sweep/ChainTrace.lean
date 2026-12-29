module

public import Sweep.ChainTime

/-! # The large-time trace tested against arbitrary complex charges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable [DecidableEq X] [NeZero L] {s : X → Site L} {b : Site L → X}

open Current

def tail (R A : Matrix X X ℝ) (d : ℝ) (q : X → ℂ) :=
  ∑ x, q x * (smooth R A d x x - A x x : ℝ)

theorem Compare.tail_sq (h : Compare K s b Q) (hk : Markov K) (hj : cutoff Q L ≤ j)
    (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) (q : X → ℂ) :
    ‖tail R (slow K ^ (2*j)) d q‖^2 ≤
      2050 * 512128^2 * (Q:ℝ)^12 / L * budget s q := by
  let A := slow K ^ (2*j)
  let z := ∑ x, q x * smooth R A d x x
  let y := ∑ x, q x * A x x
  have hp := budget_pos s q
  have hz : ‖z‖^2 ≤ 2 * Q * budget s q * (512 * 512128^2 * (Q:ℝ)^11 / L) :=
    (h.screened q (fun x => smooth R A d x x)).trans
      (mul_le_mul_of_nonneg_left (h.smoothed hk hj hr hd he) (by positivity))
  have hy : ‖y‖^2 ≤ budget s q * (512128^2 * (Q:ℝ)^7 / (L:ℝ)^3) :=
    (charge_error q (fun x => A x x)).trans (mul_le_mul
      (le_add_of_nonneg_right (norm_nonnegative _)) (h.return_sq hk hj) (square_pos _) hp)
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hm : (512128^2 * (Q:ℝ)^7 / (L:ℝ)^3) ≤ 512128^2 * (Q:ℝ)^12 / L :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq (show (7:ℕ) ≤ 12 by decide)) (show 0 ≤ (512128:ℝ)^2 by norm_num))
      (by positivity : (0:ℝ) ≤ (L:ℝ)^3)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ hl (by decide)))
  have ht : tail R A d q = z + -y := by
    rw [← sub_eq_add_neg]
    simp only [tail,z,y,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
  have hh := norm_add_two z (-y)
  rw [norm_neg] at hh
  change ‖tail R A d q‖^2 ≤ _
  rw [ht]
  simp only [div_eq_mul_inv] at hz hy hm ⊢
  linarith only [hz,hh,hy,mul_le_mul_of_nonneg_left hm hp]

end Sweep.Chain
