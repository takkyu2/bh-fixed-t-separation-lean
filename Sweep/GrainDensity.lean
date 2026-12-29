module

public import Sweep.GrainTest

/-! # The triangular density and its exact polynomial moments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


def shape (t : ℝ) (φ : ℝ → ℝ) (x : ℝ) := (1-x)*φ (t*x)

def limit (t κ : ℝ) (φ : ℝ → ℝ) := 2*κ * ∫ x in (0:ℝ)..1, shape t φ x

theorem cont (t : ℝ) (hc : Continuous φ) : Continuous (shape t φ) := by
  unfold shape
  fun_prop

theorem limit_power (t κ : ℝ) (d : ℕ) :
    limit t κ (fun x => x^d) = amplitude t d * κ := by
  have he : shape t (fun x => x^d) = fun x => t^d * (x^d - x^(d+1)) := by
    ext x
    simp only [shape,mul_pow,pow_succ]
    ring
  have h (k : ℕ) : Continuous (fun x : ℝ => x^k) := by fun_prop
  rw [limit,he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((h d).intervalIntegrable ..) ((h (d+1)).intervalIntegrable ..),
    integral_pow,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,one_div,amplitude,Lace.excess,Lace.base,
    Nat.cast_succ,add_assoc,one_add_one_eq_two]
  ring

theorem limit_add (t κ : ℝ) (hc : Continuous φ) (hd : Continuous ψ) :
    limit t κ (fun x => φ x + ψ x) = limit t κ φ + limit t κ ψ := by
  have he : shape t (fun x => φ x + ψ x) = (fun x => shape t φ x + shape t ψ x) := by
    ext; simp only [shape,mul_add]
  rw [limit,limit,limit,he,intervalIntegral.integral_add ((cont t hc).intervalIntegrable ..)
    ((cont t hd).intervalIntegrable ..),mul_add]

theorem limit_scale (t κ a : ℝ) (φ : ℝ → ℝ) :
    limit t κ (fun x => a * φ x) = a * limit t κ φ := by
  have he : shape t (fun x => a * φ x) = (fun x => a * shape t φ x) := by
    ext; simp only [shape,mul_left_comm a]
  rw [limit,limit,he,intervalIntegral.integral_const_mul,mul_left_comm]

theorem poly (hv : 0 ≤ v) (hg : 0 ≤ g)
    (h : ∀ e, Tendsto (fun L : ℕ => moment v g e i L/L) atTop (𝓝 (amplitude t e * κ)))
    (p : Polynomial ℝ) :
    Tendsto (fun L : ℕ => test v g (fun x => p.eval x) i L/L) atTop
      (𝓝 (limit t κ (fun x => p.eval x))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp' : Continuous (fun x => p.eval x) := p.continuous
    have hq' : Continuous (fun x => q.eval x) := q.continuous
    simp only [Polynomial.eval_add,plus hv hg hp' hq',limit_add _ _ hp' hq',add_div]
    exact hp.add hq
  | monomial n r =>
    have hh : Continuous (fun x : ℝ => x^n) := by fun_prop
    simp only [Polynomial.eval_monomial,scale hv hg hh,mul_div_assoc r,limit_scale,
      limit_power]
    exact (h n).const_mul r

end Sweep.Grains
