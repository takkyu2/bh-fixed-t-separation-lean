module

public import Sweep.RidgeError

/-! # Two scalar Young estimates for the block displacement -/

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

variable {z : X} {c e : ℝ}

theorem distance_young {d a B : ℝ} (he : 0 < e) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (ha : a^2 ≤ 256*d^2*B) : |a| ≤ d^2/e + 256*e*B := by
  have ht : |a| ≤ d * (16 * Real.sqrt B) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt hb]
    linarith only [ha]
  have hh := sq_nonneg (d - e * (16 * Real.sqrt B))
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hb] at hh
  rw [← mul_le_mul_iff_right₀ he,mul_add,mul_div_cancel₀ _ he.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left ht he.le,mul_nonneg (abs_nonneg a) he.le]

omit [NeZero L] in
theorem step_young {a : ℝ} (hk : Markov K) (hc : 0 < c)
    (q : X → ℝ) (n : ℕ) (x z : X) :
    |a * first K q n x z| ≤ c * walk K q n x z (fun t => t^2) +
      (a^2/c) * (slow K ^ n) x z := by
  rw [first,Matrix.of_apply,← walk_smul K q n x z a (fun t => t)]
  refine (walk_abs hk _ _ _ _ _).trans ?_
  rw [← walk_smul,← walk_value K q n x z (a^2/c),← walk_add]
  refine walk_mono hk _ _ _ _ fun t => ?_
  rw [abs_le]
  constructor <;> rw [← mul_le_mul_iff_right₀ hc] <;>
    simp only [mul_neg,mul_add,mul_div_cancel₀ _ hc.ne'] <;>
    linarith only [sq_nonneg (a-c*t),sq_nonneg (a+c*t),sq_nonneg a,
    sq_nonneg (c*t)]

end Sweep.Chain
