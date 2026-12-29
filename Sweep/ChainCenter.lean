module

public import Sweep.ChainGrid

/-! # Spectral gap, resistance and a comparison with one anchored value -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

omit [NeZero L] in
theorem subtract_min (u : X → ℝ) (c : ℝ) (hu : ∑ x, u x = 0) :
    square u ≤ ∑ x, (u x - c)^2 := by
  have he (x : X) : (u x - c)^2 = u x ^ 2 - 2*c*u x + c^2 := by ring
  simp only [square,he,sum_add_distrib,sum_sub_distrib,← mul_sum,hu,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

def Gap (K : Matrix X X ℝ) (a : ℝ) :=
  ∀ u : X → ℝ, ∑ x, u x = 0 → square u ≤ a * energy K u

theorem Compare.gap (h : Compare K s b Q) (hk : Markov K) :
    Gap K (4 * (Q:ℝ)^2 * (L:ℝ)^2) :=
  fun u hu => (subtract_min u _ hu).trans (h.poincare hk u)

theorem Compare.resistance (h : Compare K s b Q) (u : X → ℝ) (x y : X) :
    (u x - u y)^2 ≤ 192078 * Q * energy K u := by
  have ha (x : X) : (u x - u (b (s x)))^2 ≤ Q * energy K u :=
    (single_le_sum (f := fun z => (u z - u (b (s z)))^2) (fun z _ => sq_nonneg _)
      (mem_univ x)).trans (h.2.2.2.1 u)
  have hb := (Current.resistance_real (u ∘ b) (s x) (s y)).trans
    (mul_le_mul_of_nonneg_left (h.2.2.2.2 u) (by norm_num))
  simp only [Function.comp_apply] at hb
  let a := u x - u (b (s x))
  let d := u (b (s x)) - u (b (s y))
  let c := u (b (s y)) - u y
  have he : (u x - u y)^2 ≤ 3 * (a^2 + d^2 + c^2) := by
    rw [show u x - u y = a + d + c by unfold a d c; ring]
    linarith only [sq_nonneg (a-d),sq_nonneg (d-c),sq_nonneg (a-c)]
  unfold a d c at he
  linarith only [he,hb,ha x,ha y]

omit [NeZero L] in
theorem Compare.count (h : Compare K s b Q) :
    (Fintype.card X:ℝ) ≤ Q * (L:ℝ)^3 := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Mott.site_card,Nat.cast_pow]
    using h.2.1.sum (fun _ => 1) (fun _ => zero_le_one)

theorem Compare.anchor (h : Compare K s b Q) (hk : Markov K) (u : X → ℝ) (hy : u y = 0) :
    Chain.square u ≤ 192078 * (Q:ℝ)^2 * (L:ℝ)^3 * energy K u := by
  have he := sum_le_sum (s := univ) fun x _ => h.resistance u x y
  simp only [hy,sub_zero,sum_const,card_univ,nsmul_eq_mul] at he
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right h.count (mul_nonneg (Nat.cast_nonneg Q) (hk.energy_pos u))]

end Sweep.Chain
