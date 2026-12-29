module

public import Sweep.FlowDual

/-! # Exact dual witness and a volume-independent point evaluation inequality -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def witness (f : Site L → ℂ) :=
  synthesize (fun k => (green k:ℂ) * spectrum f k)

theorem testing (f : Site L → ℂ) :
    sobolev (witness f) = neg f ∧ ∑ x, conj (f x) * witness f x = (neg f:ℂ) := by
  constructor
  · rw [sobolev_eq,witness,reconstruct,neg]
    refine congrArg (· / _) (sum_congr rfl fun k _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (green_pos _).le,mul_pow,
      ← mul_assoc,sq (green k),green,← mul_assoc (delta k),mul_inv_cancel₀ (mass_pos k).ne',one_mul]
  rw [witness,duality,neg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  refine congrArg (· / _) (sum_congr rfl fun k _ => ?_)
  rw [Complex.ofReal_mul,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_left_comm]

theorem dual_upper (f : Site L → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ g, ‖∑ x, conj (f x) * g x‖ ^ 2 ≤ C * sobolev g) : neg f ≤ C := by
  obtain ⟨ha,hb⟩ := testing f
  have ht := h (witness f)
  rw [ha,hb,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq] at ht
  exact le_of_not_gt fun h' => (not_lt.mpr ht) (mul_lt_mul_of_pos_right h' (hc.trans_lt h'))

theorem point_eval (f : Site L → ℂ) (x : Site L) : ‖f x‖ ^ 2 ≤ 8003 * sobolev f := by
  let q : Site L → ℂ := fun y => if y = x then 1 else 0
  have h : neg q ≤ 8003 := by
    have he (k : Site L) : spectrum q k = wave x k := by simp [spectrum,q,mul_ite]
    simp only [neg,he,norm_wave,one_pow,mul_one]
    have := NeZero.pos L
    exact (div_le_iff₀ (by positivity)).mpr (full_mass L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by unfold sobolev lattice; positivity))
  simpa [q,ite_mul] using paired q f

end Sweep.Current
