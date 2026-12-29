module

public import Sweep.GreenTail

/-! # Uniform even moments of every current Fourier coefficient -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} {R v g C D : ℝ}


def modeCost (v C : ℝ) (p : ℕ) := 2^(p-1) * (2 * ((2*v)^p * pricePow C p))

theorem modeCost_pos (hv : 0 < v) (C : ℝ) (p : ℕ) : 0 < modeCost v C p := by
  unfold modeCost pricePow
  positivity

theorem scale_component [NeZero L] (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (i : Axis) (k : Site L) (p : ℕ) :
    Within v g (fun _ w => (‖component i k w‖ ^ 2)^p)
      (((L^3:ℕ):ℝ)^p * modeCost v C p) := by
  have hv' := zero_lt_one.trans_le hv
  have hl := NeZero.pos L
  have ht : 0 < 2*v*((L^3:ℕ):ℝ) := by positivity
  have he : ∑ x, ((wave x k).re ^ 2 + (wave x k).im ^ 2) = ((L^3:ℕ):ℝ) := by
    simp only [← norm_square,norm_wave,one_pow,sum_const,card_univ,Mott.site_card,
      nsmul_eq_mul,mul_one]
  rw [sum_add_distrib] at he
  have hu := scalar_moment hv hg hc h i (fun x => (wave x k).re)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sum_nonneg fun x _ =>
      sq_nonneg (wave x k).im)).trans_eq he) (by positivity)) ht p
  have hw := scalar_moment hv hg hc h i (fun x => (wave x k).im)
    (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (sum_nonneg fun x _ =>
      sq_nonneg (wave x k).re)).trans_eq he) (by positivity)) ht p
  have hb := (hu.add hw).scale (by positivity : (0:ℝ) ≤ 2^(p-1))
  refine (hb.weaken (by unfold modeCost; rw [mul_pow (2*v)]; exact le_of_eq (by ring))).dominate
    hv'.le hg.le (fun _ _ => by positivity) ?_
  intro n w
  rw [norm_square,real_component,imag_component]
  exact add_pow_le (sq_nonneg _) (sq_nonneg _) _

end Sweep.Current
