module

public import Sweep.GreenShift
public import Sweep.CurrentBall

/-! # Covariance and Fourier components of the unrestricted physical current -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


omit [NeZero L] in
theorem norm_wave (x k : Site L) : ‖wave x k‖ = 1 := by
  simp [wave,tensor,rootWave,norm_prod,phase_norm]

def oriented (i : Axis) (f : Site L → ℝ) (e : Edge L) : ℝ :=
  (signStep e i:ℝ) * f e.1

omit [NeZero L] in
theorem oriented_flip (i : Axis) (f : Site L → ℝ) (x : Site L) (j : Axis) :
    oriented i f (x,j,false) = -oriented i f (x,j,true) := by
  by_cases h : j = i <;> simp [oriented,signStep,h]

omit [NeZero L] in
theorem oriented_norm (i : Axis) (f : Site L → ℝ) :
    ∑ e : Edge L, oriented i f e ^ 2 = 2 * ∑ x, f x ^ 2 := by
  simp only [Edge,Fintype.sum_prod_type,Fintype.sum_bool,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single i]
  · simp [oriented,signStep,two_mul]
  · intro j _ hj; simp [oriented,signStep,hj]
  · simp

theorem signal (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (f : Site L → ℝ) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
      mass v g a * line (draw (oriented i f)) a.2.2 ^ 2) m ∧ m ≤ 2 * v * ∑ x, f x ^ 2 := by
  obtain ⟨m,h,hb⟩ := whole hv hg (field_sign (oriented_flip i f))
  refine ⟨m,h,hb.trans_eq ?_⟩
  simp only [draw,Option.elim_some,sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,oriented_norm]
  have := side_pos L
  push_cast
  field_simp

def component (i : Axis) (k : Site L) (w : Word L n) :=
  ∑ a, (w a).elim (0:ℂ) fun p => (signStep p.1 i:ℂ) * wave p.1.1 k

omit [NeZero L] in
theorem real_component (i : Axis) (k : Site L) (w : Word L n) :
    (component i k w).re = line (draw (oriented i (fun x => (wave x k).re))) w := by
  rw [component,Complex.re_sum,line]
  refine sum_congr rfl fun a _ => ?_
  cases w a <;> simp [draw,oriented]

omit [NeZero L] in
theorem imag_component (i : Axis) (k : Site L) (w : Word L n) :
    (component i k w).im = line (draw (oriented i (fun x => (wave x k).im))) w := by
  rw [component,Complex.im_sum,line]
  refine sum_congr rfl fun a _ => ?_
  cases w a <;> simp [draw,oriented]

end Sweep.Current
