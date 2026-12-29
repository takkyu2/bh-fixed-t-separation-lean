module

public import Sweep.Fock

/-! # A common total angle and free energy in the two bases -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Basis

variable {N : ℕ}

def phased (a : ℝ) (i j : Axis) (b : Bool) :=
  Mott.phase a (if j = i then (if b then 1 else -1) else 0)

theorem combine (i : Axis) (a : ℝ) (A B : Axis → ℝ) :
    (∑ j, (phased a i j true * (A j : ℂ) + phased a i j false * (B j : ℂ))) =
      (↑(∑ j, (A j + B j)) : ℂ) -
        ((1 - Real.cos a : ℝ) : ℂ) * (↑(A i + B i) : ℂ) -
        ((Real.sin a : ℂ) * Complex.I) * (↑(B i - A i) : ℂ) := by
  have he (b : Bool) : phased a i i b = Mott.phase a (if b then 1 else -1) :=
    by simp [phased]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (univ : Finset Axis)
    (fun j => A j + B j) (mem_univ i), Complex.ofReal_add, Complex.ofReal_sum]
  have he' : (∑ j ∈ univ.erase i, (phased a i j true * (A j : ℂ) +
        phased a i j false * (B j : ℂ))) =
      ∑ j ∈ univ.erase i, (↑(A j + B j) : ℂ) := by
    refine sum_congr rfl fun j hj => ?_
    simp [phased, (mem_erase.mp hj).1]
  rw [he', he, he]
  simp only [Mott.phase, Bool.false_eq_true, ite_true, ite_false, Int.cast_one, Int.cast_neg,
    mul_one, mul_neg, Complex.ofReal_neg, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one]
  ring

theorem sum_bonds (a : ℝ) (i : Axis) (m k : BH.Fock n N) :
    (∑ e : Mott.Edge (n+3), Mott.phase a (Mott.step e i) *
      (↑(Mott.boson N (Mott.src e) (Mott.dst e) (asOcc m) (asOcc k)) : ℂ)) =
      (∑ j, (phased a i j true * (BH.forward n N j m k : ℂ) +
        phased a i j false * ((BH.forward n N j)ᵀ m k : ℂ))) := by
  simp only [Mott.Edge, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [BH.forward, transpose_sum, Matrix.sum_apply, Matrix.sum_apply,
    Complex.ofReal_sum, Complex.ofReal_sum, mul_sum, mul_sum, ← sum_add_distrib]
  let E : Mott.Site (n+3) ≃ BH.Site n := Equiv.refl _
  refine Fintype.sum_equiv E _ _ fun x => ?_
  simp only [Mott.src, Mott.dst, Bool.false_eq_true, ite_true, ite_false, BH.hop_transpose,
    hop_entry]
  simp only [← site_step]
  rfl

def image (m : BH.Fock n ((n+3)^3)) : Mott.States (n+3) := asOcc m

theorem twist_entry (i : Axis) (φ : ℝ) (hg : 0 < g)
    (m k : BH.Fock n ((n+3)^3)) :
    BH.twisted n ((n+3)^3) g i (φ / (n + 3 : ℝ)) m k =
      (g • Mott.twistedH (n+3) g⁻¹ i φ) (image m) (image k) := by
  have hd : (diagonal (fun u : Mott.States (n+3) => (Mott.potential u : ℂ)))
      (image m) (image k) = (↑(diagonal BH.pairs m k) : ℂ) := by
    change (diagonal (fun u : Mott.Occ (BH.Site n) ((n+3)^3) =>
      (Mott.potential u : ℂ))) (asOcc m) (asOcc k) = _
    simp only [diagonal_apply, asOcc_injective.eq_iff, potential]
    split <;> simp
  have he : (∑ e : Mott.Edge (n+3), Mott.phase (φ / ((n+3 : ℕ) : ℝ)) (Mott.step e i) •
      (Mott.boson ((n+3)^3) (Mott.src e) (Mott.dst e)).map Complex.ofRealHom)
      (image m) (image k) =
      (↑(∑ j, (BH.forward n ((n+3)^3) j m k + (BH.forward n ((n+3)^3) j)ᵀ m k)) : ℂ) -
      ((1 - Real.cos (φ / (n+3 : ℝ)) : ℝ) : ℂ) * (↑(BH.dia n ((n+3)^3) i m k) : ℂ) -
      ((Real.sin (φ / (n+3 : ℝ)) : ℂ) * Complex.I) * (↑(BH.skew n ((n+3)^3) i m k) : ℂ) := by
    have h := (sum_bonds (φ / ((n+3 : ℕ) : ℝ)) i m k).trans
      (combine i _ (fun j => BH.forward n ((n+3)^3) j m k)
        (fun j => (BH.forward n ((n+3)^3) j)ᵀ m k))
    simp only [Nat.cast_add, Nat.cast_ofNat] at h
    simpa only [Nat.cast_add, Nat.cast_ofNat, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe] using! h
  have ha : (diagonal (fun u => g * BH.pairs u)) m k = g * diagonal BH.pairs m k := by
    simp [diagonal_apply, mul_ite]
  rw [Mott.twistedH, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, hd, he,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, mul_sub,
    ← mul_assoc (g : ℂ) _ _, mul_inv_cancel₀ (by exact_mod_cast hg.ne'), one_mul]
  simp only [BH.twisted, BH.H, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.sum_apply, BH.dia, ha, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

end Basis
end Sweep
