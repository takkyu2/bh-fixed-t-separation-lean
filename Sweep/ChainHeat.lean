module

public import Sweep.ChainDiffuse

/-! # Uniform return bound including killing at an arbitrary set of states -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

theorem entry (A K : Matrix X X ℝ) (x y : X) :
    2*(A*K) x y ≤ square (fun z => A x z) + square (fun z => K z y) := by
  simp only [Matrix.mul_apply,mul_sum,square,← sum_add_distrib]
  exact sum_le_sum fun z _ => by linarith only [sq_nonneg (A x z - K z y)]

variable [DecidableEq X] {a : ℝ} {B L r : ℕ}

theorem Nash.heat (h : Nash K L a B) (hk : Markov K)
    (ha : 1 ≤ a) (hb : 1 ≤ B) (hr : 1 ≤ r) (hl : r ≤ L) (hj : 2 * clock B r ≤ j) (x y : X) :
    (slow K ^ j) x y ≤ 2*a / (r:ℝ)^3 := by
  have hu := h.row hk ha hb hr hl (show clock B r ≤ j-clock B r by omega) x
  have hv := h.column hk ha hb hr hl (le_refl (clock B r)) y
  conv_lhs => rw [show j = j-clock B r + clock B r by omega,pow_add]
  linarith only [entry (slow K ^ (j-clock B r)) (slow K ^ clock B r) x y,hu,hv]

theorem killed (hk : Markov K) (ha : ∀ x y, 0 ≤ A x y) (hu : ∀ x y, A x y ≤ K x y)
    (j : ℕ) (x y : X) : (A^j) x y ≤ (K^j) x y := by
  induction j generalizing x y with
  | zero => rw [pow_zero,pow_zero]
  | succ j ih =>
    rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
    exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (ih z y) (ha x z)).trans
      (mul_le_mul_of_nonneg_right (hu x z) ((hk.pow j).1 z y))

theorem Nash.heat_killed (h : Nash K L a B) (hk : Markov K)
    (ha : 1 ≤ a) (hb : 1 ≤ B) (hr : 1 ≤ r) (hl : r ≤ L) (hj : 2 * clock B r ≤ j)
    (hp : ∀ x y, 0 ≤ A x y) (hu : ∀ x y, A x y ≤ slow K x y) (x y : X) :
    (A^j) x y ≤ 2*a / (r:ℝ)^3 :=
  (killed hk.slow_markov hp hu j x y).trans (h.heat hk ha hb hr hl hj x y)

end Sweep.Chain
