module

public import Sweep.ChainInverse

/-! # Splitting off the constant eigenvector before estimating a trace -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def unitMass (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹
def drift (X : Type) [Fintype X] (d : ℝ) := unitMass X / (1-d)
def projected (A : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => A x y - unitMass X
def smooth (R A : Matrix X X ℝ) (d : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y => (R*A) x y - drift X d

theorem project_mean (ha : Markov A) (y : X) : ∑ x, projected A x y = 0 := by
  have : Nonempty X := ⟨y⟩
  simp only [projected,Matrix.of_apply,sum_sub_distrib,ha.2.2,sum_const,card_univ,
    nsmul_eq_mul,unitMass,mul_inv_cancel₀ (by positivity : (Fintype.card X:ℝ) ≠ 0),sub_self]

theorem project_square (ha : Markov A) (y : X) :
    square (fun x => projected A x y) ≤ square (fun x => A x y) := by
  have hh := subtract_min (fun x => projected A x y) (-unitMass X) (project_mean ha y)
  simpa only [projected,Matrix.of_apply,sub_neg_eq_add,sub_add_cancel,square] using hh

theorem smooth_flip (hc : Commute R A) (d : ℝ) :
    (smooth R A d)ᵀ = smooth Rᵀ Aᵀ d := by
  ext x y
  simp only [smooth,transpose_apply,Matrix.of_apply,← transpose_mul,hc.eq]

theorem smooth_add (ht : Markov T) (R A : Matrix X X ℝ) (d : ℝ) :
    smooth R (A*T) d = smooth R A d * T := by
  ext x y
  simp only [smooth,Matrix.of_apply,← mul_assoc]
  simp only [Matrix.of_apply,Matrix.mul_apply,sub_mul,sum_sub_distrib,
    ← mul_sum,ht.2.2,mul_one]

variable [DecidableEq X]

theorem Renew.tilt (h : Renew d K R) (hk : Markov K) (he : d < 1) (A : Matrix X X ℝ) (y : X) :
    Tilt K d (fun x => projected A x y) (fun x => smooth R A d x y) := by
  intro x
  have ht := congrArg (fun T : Matrix X X ℝ => T x y) (h.action A)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at ht
  have hn : drift X d * (1-d) = unitMass X := div_mul_cancel₀ _ (sub_pos.mpr he).ne'
  have hv : (K *ᵥ (fun z => smooth R A d z y)) x = (K*(R*A)) x y - drift X d := by
    simp only [smooth,Matrix.of_apply,mulVec,dotProduct,mul_sub,sum_sub_distrib,← sum_mul,
      hk.2.1,one_mul,Matrix.mul_apply]
  rw [hv]
  simp only [smooth,projected,Matrix.of_apply]
  linarith only [hn,ht]

end Sweep.Chain
