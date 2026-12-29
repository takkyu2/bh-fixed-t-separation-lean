module

public import Sweep.FreeCycles

/-! # Differentiating the canonical coefficient by marking one label -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


variable {U : ℝ → X → ℝ} {D : X → ℝ} {t : ℝ}

omit [Fintype X] in
theorem joint_deriv (h : ∀ a, HasDerivAt (fun u => U u a) (U t a * D a) t)
    (σ : SnX n) (x : Fin n → X) :
    HasDerivAt (fun u => joint (U u) σ x) (joint (U t) σ x * ∑ i, D (x i)) t := by
  let B (i : Fin n) (u : ℝ) := if x (σ i) = x i then U u (x i) else 0
  have hb (i : Fin n) (_ : i ∈ univ) : HasDerivAt (B i) (B i t * D (x i)) t := by
    by_cases hi : x (σ i) = x i
    · simpa only [B,ite_eq_left hi] using h (x i)
    simp only [B,ite_eq_right hi,zero_mul]
    exact hasDerivAt_const _ _
  have ht := HasDerivAt.finsetProd hb
  change HasDerivAt (fun u => ∏ i, B i u) ((∏ i, B i t) * ∑ i, D (x i)) t
  convert ht using 1
  · funext u; exact (Finset.prod_apply _ _ B).symm
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul,← mul_assoc,prod_erase_mul _ _ hi]

theorem coeff_deriv (h : ∀ a, HasDerivAt (fun u => U u a) (U t a * D a) t) (n : ℕ) :
    HasDerivAt (fun u => coeff (U u) n)
      (∑ j ∈ range n, (∑ a, U t a^(j+1) * D a) * coeff (U t) (n-(j+1))) t := by
  have ht := label_test (U t) n (fun _ => D)
  rw [← ht]
  unfold coeff
  apply HasDerivAt.div_const
  exact HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun x _ => joint_deriv h σ x

def velocity (v : ℝ) (i : Axis) (t : ℝ) (k : Site L) :=
  -2*v*Real.sin (angle (k i)+t)

theorem dispersion_deriv (i : Axis) (t : ℝ) (k : Site L) :
    HasDerivAt (fun u => dispersion i u k) (-2*Real.sin (angle (k i)+t)) t := by
  have he : -2*Real.sin (angle (k i)+t) =
      ∑ j : Axis, if j = i then -2*Real.sin (angle (k i)+t) else 0 := by simp
  rw [he]
  unfold dispersion
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : j = i
  · subst j
    simpa [localAngle] using (((hasDerivAt_id' t).const_add (angle (k i))).cos.const_mul 2)
  simp only [localAngle,ite_eq_right h]
  exact hasDerivAt_const _ _

theorem weight_deriv (v : ℝ) (i : Axis) (t : ℝ) (k : Site L) :
    HasDerivAt (fun u => unitWeight v i u k) (unitWeight v i t k * velocity v i t k) t := by
  convert (((dispersion_deriv i t k).sub_const 6).const_mul v).exp using 1
  · rfl
  unfold unitWeight velocity
  ring

end Bose
end Sweep
