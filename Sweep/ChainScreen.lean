module

public import Sweep.ChainDiagonal

/-! # Duality without a mean-zero restriction at the box scale -/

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

def screen (K : Matrix X X ℝ) (L : ℕ) (u : X → ℝ) :=
  (1/(L:ℝ))^2 * square u + energy K u

omit [NeZero L] in
theorem Markov.screen_pos (hk : Markov K) (L : ℕ) (u : X → ℝ) : 0 ≤ screen K L u :=
  add_nonneg (mul_nonneg (sq_nonneg _) (square_pos _)) (hk.energy_pos _)

omit [NeZero L] in
theorem Compare.screen_lift (h : Compare K s b Q) (u : X → ℝ) :
    sobolev (fun z => (u (b z):ℂ)) ≤ Q * screen K L u := by
  rw [sobolev,grid_eq (fun z => u (b z)),screen,mul_add,mul_left_comm (Q:ℝ) _ (Chain.square _)]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.2.2.1.sum (fun x => u x ^ 2)
    fun _ => sq_nonneg _) (sq_nonneg _)) (h.2.2.2.2 u)

theorem Compare.screened (h : Compare K s b Q) (q : X → ℂ) (u : X → ℝ) :
    ‖∑ x, q x * u x‖ ^ 2 ≤ 2 * Q * budget s q * screen K L u := by
  let d := fun x => u x - u (b (s x))
  let v := fun z => (u (b z):ℂ)
  have hp : (0:ℝ) ≤ ∑ x, ‖q x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : Chain.square d ≤ Q * screen K L u := (h.2.2.2.1 u).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (square_pos _))) (Nat.cast_nonneg Q))
  have ha := (charge_error q d).trans (mul_le_mul_of_nonneg_left ht hp)
  have hb := (weighted_pair (collect s q) v).trans
    (mul_le_mul_of_nonneg_left (h.screen_lift u) (norm_nonnegative _))
  have he : ∑ x, q x * u x = (∑ x, q x * d x) + ∑ z, collect s q z * v z := by
    rw [collect_pair,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    simp [d,v]
  rw [he,budget]
  refine (norm_add_two _ _).trans ?_
  linarith only [ha,hb]

theorem Compare.screened_real (h : Compare K s b Q) (q u : X → ℝ) :
    (∑ x, q x * u x)^2 ≤ 2 * Q * budget s (fun x => q x) * screen K L u := by
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using h.screened (fun x => q x) u

end Sweep.Chain
