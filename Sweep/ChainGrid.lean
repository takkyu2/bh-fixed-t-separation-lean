module

public import Sweep.ChainMap

/-! # Transfer of cubic Nash and Poincaré inequalities -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

theorem Compare.nash (h : Compare K s b Q) (hk : Markov K) :
    Nash K L (256064 * (Q:ℝ)^3) (3*Q^2) := by
  intro r hr hl u hu he
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hh := Current.nash_real (u ∘ b) (show 0 < (r:ℝ)/2 by positivity)
    (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact_mod_cast hl)
  have hf := h.2.2.1.sum u hu
  rw [he,mul_one] at hf
  have ht := pow_le_pow_left₀ (sum_nonneg fun z _ => hu (b z)) hf 2
  have ht' : ∑ z, (u (b z))^2 ≤
      16004 / ((r:ℝ)/2)^3 * (Q:ℝ)^2 + 2*((r:ℝ)/2)^2 * (Q * energy K u) := by
    simp only [Function.comp_apply,abs_of_nonneg (hu _)] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
      (mul_le_mul_of_nonneg_left (h.2.2.2.2 u) (by positivity)))
  have hd := h.square u 0
  simp only [sub_zero] at hd
  refine hd.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left ht' (by positivity))).trans ?_)
  have hm := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ (n := 2) hr')) (mul_nonneg (Nat.cast_nonneg Q) (hk.energy_pos u))
  push_cast
  rw [div_pow,div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  linarith only [hm]

def center (b : Site L → X) (u : X → ℝ) := (∑ z, u (b z)) / ((L^3:ℕ):ℝ)

theorem Compare.poincare (h : Compare K s b Q) (hk : Markov K) (u : X → ℝ) :
    ∑ x, (u x - center b u)^2 ≤ 4 * (Q:ℝ)^2 * (L:ℝ)^2 * energy K u := by
  have hh := (Current.poincare_real (u ∘ b)).trans
    (mul_le_mul_of_nonneg_left (h.2.2.2.2 u) (by positivity))
  refine (h.square u (center b u)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_)
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hl : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hm := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ (n := 2) hl)) (mul_nonneg (Nat.cast_nonneg Q) (hk.energy_pos u))
  linarith only [hm]

end Sweep.Chain
