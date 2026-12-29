module

public import Sweep.TwinProduct
public import Sweep.BondWord

/-! # Exact word expansion of both readings from the same events -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512

open NormedSpace
open scoped Matrix.Norms.Operator

variable {L K n m : ℕ} {r B t : ℝ}


def along (u : Event L → ℝ × ℝ) (w : Word L n) := ∑ j, u (w j)

theorem along_cons (u : Event L → ℝ × ℝ) (e : Event L) (w : Word L n) :
    along u (Fin.cons e w) = u e + along u w := by
  simp only [along,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

variable {δ : Site L → Site L → ℝ} {C : Pick (L^3)} {u : Event L → ℝ × ℝ}
variable (hm : ∀ x e, rate r B x e ≠ 0 → inputs (L^3) δ C x (advance x e) = u e)

include hm in
theorem jet_action  (x : Named L) (a : Index) (g : Store (Site L) (L^3) → ℝ) :
    (∑ z, addJet δ C (generator L r B) (x,a) z * g z) =
      ∑ e : Event L, rate r B x e *
        ∑ k : Index, meter (u e) a k * g (advance x e,k) := by
  rw [Fintype.sum_prod_type]
  simp only [addJet,of_apply,mul_assoc,← mul_sum]
  rw [generator_action r B x (fun y =>
    ∑ k : Index, meter (inputs (L^3) δ C x y) a k * g (y,k))]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : rate r B x e = 0
  · rw [he,zero_mul,zero_mul]
  rw [hm x e he]

include hm in
theorem jet_words  (x y : Named L) (a b : Index) (n : ℕ) :
    (addJet δ C (generator L r B) ^ n) (x,a) (y,b) =
      ∑ w : Word L n, if finish x w = y then
        weight r B x w * meter (along u w) a b else 0 := by
  induction n generalizing x a with
  | zero =>
    have ht (w : Word L 0) : along u w = 0 := by simp [along]
    by_cases h : x = y <;> simp [ht,Matrix.one_apply,h,meter_zero]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,jet_action hm,sum_words]
    refine sum_congr rfl fun e _ => ?_
    simp only [ih,finish_cons,weight_cons,along_cons,meter_add,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases he : finish (advance x e) w = y
    · simp only [he,ite_true,Matrix.mul_apply,mul_sum]
      exact sum_congr rfl fun k _ => by ring
    simp [he]

theorem jet_exponential (hδ : ∀ x, δ x x = 0) (r B h : ℝ) (C : Pick (L^3)) :
    exp (addJet δ C (generator L r B)) = Real.exp (Mott.offset L B) •
      propagated δ (L^3) h B (cubicRates L r) C := by
  rw [generator_eq, jet_sum, jet_smul, jet_smul, jet_one hδ,exp_shift]
  unfold propagated
  rw [drift_cubic,← jet_smul _ _ (-B),← jet_smul _ _ B,smul_neg,neg_smul]

variable (hδ : ∀ x, δ x x = 0)
include hm hδ

theorem jet_raw (h : ℝ) (x y : Named L) :
    HasSum (fun n => ∑ w : Word L n,
      (if finish x w = y then (n.factorial : ℝ)⁻¹ * weight r B x w else 0) *
      meter (along u w) start finishAt)
      (Real.exp (Mott.offset L B) * propagated δ (L^3) h B (cubicRates L r) C
        (x,start) (y,finishAt)) := by
  have hs := matrix_series_entry (addJet δ C (generator L r B)) (x,start) (y,finishAt)
  rw [jet_exponential hδ r B h C,Matrix.smul_apply,smul_eq_mul] at hs
  simpa only [smul_eq_mul,jet_words hm,ite_mul,mul_ite,mul_zero,zero_mul,
    mul_sum,mul_assoc] using hs

theorem jet_mass (h : ℝ)  (σ : Wiring (L^3))
     (x : Named L) :
    HasSum (fun n => ∑ w : Word L n, mass r B (σ,x,w) * meter (along u w) start finishAt)
      (propagated δ (L^3) h B (cubicRates L r) C (x,start) (x ∘ σ,finishAt) /
        (Nat.factorial (L^3) * Z L r B)) := by
  have hs := ((jet_raw hm hδ h x (x ∘ σ)).mul_left (Real.exp (-(Mott.offset L B)))).div_const
    (Nat.factorial (L^3) * Z L r B)
  rw [← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hs
  simpa only [mass,Mott.raw,div_mul_eq_mul_div,mul_assoc,mul_sum,sum_div] using hs

end Mott.Wind.Twin
