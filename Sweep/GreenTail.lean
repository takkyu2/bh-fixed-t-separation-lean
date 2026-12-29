module

public import Sweep.GreenAverage

/-! # Even moments of a scalar current for any deterministic spatial profile -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} {R v g C D : ℝ}


variable {T : ℝ}

theorem scalar_laplace [NeZero L] (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (i : Axis) (f : Site L → ℝ) (ht : 2*v*(∑ x, f x ^ 2) ≤ T) {r : ℝ} (hr : r^2 * T = 1) :
    Within v g (fun _ w => Real.exp (r * line (draw (oriented i f)) w)) (Real.exp C) := by
  let z := fun e => r * oriented i f e
  have ho : Oriented (draw z) := field_sign (fun x j => by
    simp only [z,oriented_flip,mul_neg])
  have hb : v * ∑ e, z e ^ 2 ≤ 1 := by
    simp only [z,mul_pow,← mul_sum,oriented_norm]
    rw [← hr]
    exact le_trans (by ring_nf; exact le_rfl)
      (mul_le_mul_of_nonneg_left ht (sq_nonneg r))
  obtain ⟨m,hm,hu⟩ := laplace hv hg hc h hb ho
  refine ⟨m,?_,hu.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_right hc hb))⟩
  have he {n : ℕ} (w : Word L n) : line (draw z) w = r * line (draw (oriented i f)) w := by
    rw [line,line,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    cases w a <;> simp [draw,z]
  simp_rw [he] at hm
  exact hm

theorem even_exp (p : ℕ) (x : ℝ) :
    (x ^ 2)^p ≤ ((2*p).factorial:ℝ) * (Real.exp x + Real.exp (-x)) := by
  have hh := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) (2*p)
  rw [pow_mul,sq_abs,div_le_iff₀ (by positivity),mul_comm] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le

def pricePow (C : ℝ) (p : ℕ) := ((2*p).factorial:ℝ) * (Real.exp C + Real.exp C)

theorem scalar_moment [NeZero L] (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (i : Axis) (f : Site L → ℝ) (ht : 2*v*(∑ x, f x ^ 2) ≤ T) (hp : 0 < T) (p : ℕ) :
    Within v g (fun _ w => (line (draw (oriented i f)) w ^ 2)^p) (T^p * pricePow C p) := by
  let r := (Real.sqrt T)⁻¹
  have hr : r^2*T = 1 := by unfold r; rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have h₁ := scalar_laplace hv hg hc h i f ht hr
  have h₂ := scalar_laplace hv hg hc h i f ht (show (-r)^2*T = 1 by rw [neg_sq,hr])
  refine (((h₁.add h₂).scale (Nat.cast_nonneg (α := ℝ) (2*p).factorial)).scale
    (pow_nonneg hp.le p)).dominate (zero_le_one.trans hv) hg.le (fun _ _ => by positivity) ?_
  intro n w
  let x := line (draw (oriented i f)) w
  have hh := mul_le_mul_of_nonneg_left (even_exp p (r*x)) (pow_nonneg hp.le p)
  rw [mul_pow,← mul_pow,← mul_assoc,mul_comm T,hr,one_mul,← neg_mul] at hh
  exact hh

end Sweep.Current
