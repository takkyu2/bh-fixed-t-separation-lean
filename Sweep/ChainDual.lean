module

public import Sweep.ChainCharge

/-! # Dual bound on nonreversible graphs by the physical current norm -/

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

def budget (s : X → Site L) (q : X → ℂ) := (∑ x, ‖q x‖ ^ 2) + neg (collect s q)

theorem budget_pos (s : X → Site L) (q : X → ℂ) : 0 ≤ budget s q :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (norm_nonnegative _)

theorem norm_add_two (z w : ℂ) : ‖z+w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2,
    sq_nonneg (‖z‖-‖w‖)]

theorem Compare.dual (h : Compare K s b Q) (hk : Markov K) (q : X → ℂ)
    (hu : ∑ x, u x = 0) :
    ‖∑ x, q x * u x‖ ^ 2 ≤ 10 * (Q:ℝ)^3 * budget s q * energy K u := by
  let d := fun x => u x - u (b (s x))
  let v := fun z => (u (b z):ℂ)
  have hp : (0:ℝ) ≤ ∑ x, ‖q x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ha := (charge_error q d).trans (mul_le_mul_of_nonneg_left (h.2.2.2.1 u) hp)
  have hb := (weighted_pair (collect s q) v).trans
    (mul_le_mul_of_nonneg_left (h.lift hk hu) (norm_nonnegative _))
  have he : ∑ x, q x * u x = (∑ x, q x * d x) + ∑ z, collect s q z * v z := by
    rw [collect_pair,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    simp [d,v]
  rw [he,budget]
  have hm : (Q:ℝ) ≤ (Q:ℝ)^3 := le_self_pow₀ (by exact_mod_cast h.1) (by decide)
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (hk.energy_pos u)) hp
  have hd := mul_nonneg hp (mul_nonneg (Nat.cast_nonneg Q) (hk.energy_pos u))
  refine (norm_add_two _ _).trans ?_
  linarith only [ha,hb,ht,hd]

theorem Compare.dual_real (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ)
    (hu : ∑ x, u x = 0) :
    (∑ x, q x * u x)^2 ≤ 10 * (Q:ℝ)^3 * budget s (fun x => q x) * energy K u := by
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using h.dual hk (fun x => q x) hu

end Sweep.Chain
