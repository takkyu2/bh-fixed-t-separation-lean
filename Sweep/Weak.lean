module

public import Sweep.Twist
public import BH.Winding

/-! # Finite-volume weak-coupling window at a single physical temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Basis

def equiv (n : ℕ) : BH.Fock n ((n+3)^3) ≃ Mott.States (n+3) := states n _

theorem free_eq (n : ℕ) (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    BH.freePhysical n ((n+3)^3) 1 (1*g) v⁻¹ i =
      Mott.Wind.free (n+3) g g⁻¹ v i := by
  funext φ
  rw [BH.freePhysical, one_mul, div_one, one_mul, BH.free, ite_eq_right (inv_ne_zero hv.ne'),
    Mott.Wind.free, Mott.Wind.traceφ, Complex.ofReal_inv, inv_neg, inv_inv,
    neg_mul, mul_comm v⁻¹, ← div_eq_mul_inv, neg_div]
  congr 4
  apply trace_exp (equiv n)
  intro x y
  rw [Matrix.smul_apply, Matrix.smul_apply, twist_entry i φ hg, Complex.real_smul,
    Complex.ofReal_neg, smul_eq_mul]
  rfl

end Basis

theorem stiffness_eq (n : ℕ) (hv : 0 < v) (hg : 0 < g) (i : Axis) :
    Y v g i (n+3) = BH.stiffness n ((n+3)^3) 1 (1*g) v⁻¹ i / 1 := by
  rw [Y_curvature (by omega) hv hg, Mott.Wind.helicity, BH.stiffness,
    BH.volume_eq, Basis.free_eq n hv hg i, div_one]
  simp only [Nat.cast_add, Nat.cast_ofNat]

theorem upper (hv : 0 < v) (hg : 0 < g) (i : Axis) (hL : 3 ≤ L) : Y v g i L ≤ 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm, stiffness_eq n hv hg]
  obtain ⟨h₁,h₂⟩ := BH.optical_chain n ((n+3)^3) one_pos (1*g) (inv_pos.mpr hv).le i
  simpa only [BH.rho_unit, mul_one] using h₁.trans h₂

theorem weak_lower (hv : 0 < v) (hg : 0 < g) (hg' : g ≤ 1/2^26)
    (hT : v⁻¹ ≤ g / 2^18) (i : Axis) (hL : 3 ≤ L) :
    161/100 ≤ Y v g i L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm, stiffness_eq n hv hg]
  have hρ : BH.rho n ((n+3)^3) ≤ 2 := by rw [BH.rho_unit]; norm_num
  have t := BH.quantitative_bounds (by positivity) hρ one_pos hg hg' (inv_pos.mpr hv).le
    (by simpa only [BH.rho_unit, mul_one] using hT)
  simpa only [BH.rho_unit, mul_one] using t.2.2 i

theorem weak_window (hv : 2^45 ≤ v) (hg : g ∈ Set.Icc (1/2^27) (1/2^26))
    (i : Axis) (hL : 3 ≤ L) : 161/100 ≤ Y v g i L ∧ Y v g i L ≤ 2 := by
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) hg.1
  refine ⟨weak_lower hv' hg' hg.2 ?_ i hL, upper hv' hg' i hL⟩
  refine (inv_anti₀ (by norm_num) hv).trans ?_
  linarith only [hg.1]

end Sweep
