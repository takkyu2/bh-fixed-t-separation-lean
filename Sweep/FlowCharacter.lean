module

public import Sweep.GreenWaves

/-! # Characters, orthogonality and convolution on the physical torus -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


omit [NeZero L] in
theorem switch_wave (x k : Site L) : wave x k = wave k x := by
  simp only [wave,tensor,of_apply,rootWave,angle]
  exact prod_congr rfl fun j _ => by congr 1; ring

theorem wave_add (x k l : Site L) : wave x (k+l) = wave x k * wave x l := by
  simp only [wave,tensor,of_apply,rootWave,Pi.add_apply,← prod_mul_distrib]
  have h (θ : ℝ) (n : ℕ) : cis (θ * n) = cis θ ^ n := by
    rw [cis,cis,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [h,phase_add,mul_pow]

theorem wave_zero (x : Site L) : wave x 0 = 1 := by
  simp [wave,tensor,rootWave,angle]

omit [NeZero L] in
theorem wave_bar (x k : Site L) : conj (wave x k) = (wave x k)⁻¹ :=
  (Complex.inv_eq_conj (norm_wave _ _)).symm

omit [NeZero L] in
theorem wave_orthogonal (k l : Site L) :
    ∑ x, conj (wave x k) * wave x l = if k = l then ((L^3:ℕ):ℂ) else 0 := by
  simp only [wave_bar]
  simp only [wave,tensor,of_apply,← prod_inv_distrib,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Fin L)
    (fun i j => (rootWave L j (k i))⁻¹ * rootWave L j (l i))]
  simp only [root_orthogonal]
  by_cases h : k = l
  · subst l; simp [Axis]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def spectrum (f : Site L → ℂ) (k : Site L) := ∑ x, wave x k * f x

def synthesize (a : Site L → ℂ) (x : Site L) :=
  (∑ k, conj (wave x k) * a k) / ((L^3:ℕ):ℂ)

theorem shift_spectrum (f : Site L → ℂ) (k l : Site L) :
    spectrum (fun x => f x * wave x l) k = spectrum f (k+l) := by
  simp only [spectrum,wave_add]
  exact sum_congr rfl fun _ _ => by ring

end Sweep.Current
