module

public import Sweep.SpaceVisit

/-! # Energy and mass of a clipped triangular potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {w : ℝ}

theorem Markov.clipped (hk : Markov K) (n : ℕ) (y : X) (hw : 0 ≤ w) :
    energy K (clip (cone K n y) w) ≤ 2*n*w ∧
      square (clip (cone K n y) w) ≤ (n:ℝ)^2*w := by
  let u := cone K n y
  let v := clip u w
  have hv (x : X) : 0 ≤ v x := le_min (hk.cone_pos n y x) hw
  constructor
  · refine (hk.clip_energy (cone K n y) w).trans ?_
    have he (x : X) : v x * (u x - (K *ᵥ u) x) ≤ (n*w) * ((1 : Matrix X X ℝ) x y) := by
      rw [show u x - (K *ᵥ u) x = _ from cone_identity K n y x]
      refine (mul_le_mul_of_nonneg_left (sub_le_self _ (hk.visits_pos n x y)) (hv x)).trans ?_
      rw [Matrix.one_apply]
      split
      · rw [mul_one,mul_one,mul_comm]
        exact mul_le_mul_of_nonneg_left (clip_limit u w x) (Nat.cast_nonneg n)
      simp
    have ht := sum_le_sum (s := univ) fun x _ => he x
    simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte] at ht
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hk.cone_mass n y) hw)
  rw [sum_mul]
  exact sum_le_sum fun x _ => by
    rw [sq]
    exact mul_le_mul (clip_under u w x) (clip_limit u w x) (hv x) (hk.cone_pos n y x)

theorem Markov.base_energy (hk : Markov K) (u : X → ℝ) :
    energy K u = 2 * energy (slow K) u := by
  rw [hk.energy_eq,hk.slow_markov.energy_eq]
  simp only [slow_apply,← mul_div_assoc,mul_add,← sq,← sum_div,sum_add_distrib,square]
  ring

theorem Markov.clip_screen (hk : Markov K) (n L : ℕ) (y : X) (hw : 0 ≤ w) :
    screen K L (clip (cone (slow K) n y) w) ≤
      ((1/(L:ℝ))^2 * n + 4) * n * w := by
  obtain ⟨ha,hb⟩ := hk.slow_markov.clipped n y hw
  rw [screen,hk.base_energy]
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)

end Sweep.Chain
