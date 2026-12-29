module

public import Sweep.CountHops

/-! # Returning the tagged heat kernel to the full positive series -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def finalSite (x : Config L) (w : Word L n) := (List.ofFn w).foldl advance x

def along (v g : ℝ) (A : Finset (Label L)) (x : Config L) (w : Word L n) :=
  weight v g x w * Real.exp (3 * activity A w)

theorem along_cons (v g : ℝ) (A : Finset (Label L)) (x : Config L) (w : Word L n)
    (e : Event L) :
    along v g A x (Fin.cons e w) =
      rate v g x e * Real.exp (3*visit A e) * along v g A (advance x e) w := by
  simp only [along,weight,List.ofFn_cons,List.foldr_cons,activity,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,mul_add,Real.exp_add]
  ring

theorem counted_pow (v g : ℝ) (A : Finset (Label L)) (x : Config L)
    (f : Config L → ℝ) (n : ℕ) :
    (∑ y, (counted v g A ^ n) x y * f y) =
      ∑ w : Word L n, along v g A x w * f (finalSite x w) := by
  induction n generalizing x with
  | zero => simp [along,activity,weight,finalSite,Matrix.one_apply,ite_mul]
  | succ n ih =>
    rw [pow_succ' (counted v g A),Mott.sum_words]
    simp only [Matrix.mul_apply,sum_mul,along_cons,mul_assoc,finalSite,List.ofFn_cons,
      List.foldl_cons]
    rw [sum_comm]
    unfold finalSite at ih
    simp_rw [← mul_sum,ih]
    simpa only [mul_assoc,finalSite] using counted_action v g A x (fun y => ∑ w : Word L n, along v g A y w * f (finalSite y w))

theorem counted_entry (v g : ℝ) (A : Finset (Label L)) (x y : Config L) (n : ℕ) :
    (counted v g A ^ n) x y =
      ∑ w : Word L n, if finalSite x w = y then along v g A x w else 0 := by
  simpa [mul_ite] using counted_pow v g A x (fun z => if z = y then 1 else 0) n

theorem counted_mass (v g : ℝ) (A : Finset (Label L)) (σ : Perm L) :
    HasSum (fun n => ∑ x : Config L, ∑ w : Word L n,
      mass v g (σ,x,w) * Real.exp (3 * activity A w))
      (sewn (v*g) (changed v (amplified v) A) σ / ((L^3).factorial * Z L v g)) := by
  have ht : HasSum (fun n => ∑ x : Config L, ∑ w : Word L n,
      raw v g (σ,x,w) * Real.exp (3 * activity A w))
      (Real.exp (shift L v g) * sewn (v*g) (changed v (amplified v) A) σ) := by
    rw [sewn,mul_sum]
    apply hasSum_sum
    intro x _
    have h := Mott.matrix_series_entry (counted v g A) x (x ∘ σ)
    rw [show exp (counted v g A) = Real.exp (shift L v g) •
        exp (cloud L (v*g) (changed v (amplified v) A)) from Mott.exp_shift _ _,
      Matrix.smul_apply,smul_eq_mul] at h
    simp only [counted_entry,along,finalSite,smul_eq_mul,mul_sum] at h
    convert h using 1
    funext n
    refine sum_congr rfl fun w _ => ?_
    change (if finalSite x w = x ∘ σ then (n.factorial:ℝ)⁻¹ * weight v g x w else 0) *
      Real.exp (3 * activity A w) = (n.factorial:ℝ)⁻¹ *
      (if finalSite x w = x ∘ σ then weight v g x w * Real.exp (3 * activity A w) else 0)
    split <;> ring
  have hh := ht.mul_left (factor L v g)
  have he (z : ℝ) : factor L v g * (Real.exp (shift L v g)*z) = z / ((L^3).factorial * Z L v g) := by
    rw [factor,div_mul_eq_mul_div,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  rw [he] at hh
  simpa only [mass_raw,mul_assoc,mul_sum] using hh

end Kernel
end Sweep
