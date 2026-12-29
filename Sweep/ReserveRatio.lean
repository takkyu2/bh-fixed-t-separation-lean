module

public import Sweep.ReserveSlide

/-! # Comparison with the centered level with a constant independent of volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y f : Ω → ℝ} {b v a : ℝ}

theorem slice_ratio {x y Z z C : ℝ}
    (hv : 0 < v) (hb : 0 < b) (hx : 0 ≤ x) (hz : 0 < z) (hZ : 0 < Z)
    (h₁ : v^2 ≤ b * a) (h₂ : Z ≤ C * v * z)
    (h₃ : (a * y)^2 ≤ 2 * (b * v^2 * Z) * x) :
    (y/z)^2 ≤ 2 * b^3 * C^2 * (x/Z) := by
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) hZ]
  apply le_of_mul_le_mul_left _ (show 0 < (v^2)^2 by positivity)
  calc
    _ ≤ (b*a)^2 * (y^2*Z) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sq_nonneg _) h₁ 2) (by positivity)
    _ = (a*y)^2 * (b^2*Z) := by ring
    _ ≤ 2 * (b * v^2 * Z) * x * (b^2*Z) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = (2 * b^3 * v^2 * x) * Z^2 := by ring
    _ ≤ (2 * b^3 * v^2 * x) * (C*v*z)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZ.le h₂ 2) (by positivity)
    _ = _ := by ring

theorem Regular.slice_local (h : P.Regular Q X Y b v a) {C : ℝ}
    (hz : 0 < P.level Q 0) (hZ : 0 < P.total)
    (hc : P.total ≤ C * v * P.level Q 0)
    (k : ℤ) (hb : P.eval (fun u => X u * (flag (k < Q u + 1) * f u)) =
      P.eval (fun u => Y u * (flag (k < Q u) * f u))) :
    (P.eval (fun u => flag (Q u = k) * f u) / P.level Q 0)^2 ≤
      2 * b^3 * C^2 * (P.eval (fun u => f u ^ 2) / P.total) :=
  slice_ratio h.scale (zero_lt_one.trans_le h.bound) (P.eval_nonneg fun _ _ => sq_nonneg _)
    hz hZ h.many hc (slice_bound k hb h.moment)

end Mott.Weighted
