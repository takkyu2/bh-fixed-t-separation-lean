module

public import Sweep.CurrentWord
public import Sweep.Extension

/-! # Projection to a closing subgroup and the two signed-current insertions -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def bill (v g : ℝ) (F : Word L n → ℝ) :=
  ∑ r : H₀, ∑ x : Config L, ∑ w : Word L n, mass v g (r.val,x,w) * F w

theorem bill_eq (v g : ℝ) (F : Word L n → ℝ) :
    bill H₀ v g F = factor L v g *
      ((n.factorial:ℝ)⁻¹ * trace (joiner H₀ * weighted v g F)) := by
  rw [sealed_trace]
  simp only [bill,mass_raw,weighted,of_apply,mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  have hr : raw v g (r.val,x,w) =
      if finalSite x w = x ∘ r.val then (n.factorial:ℝ)⁻¹ * weight v g x w else 0 := rfl
  rw [hr]
  split <;> ring

def projected (v g : ℝ) := joiner H₀ * exp (walk L v g)

theorem bill_total (hv : 0 ≤ v) (hg : 0 ≤ g) :
    factor L v g * trace (projected H₀ v g) = ∑ r : H₀, law v g r.val := by
  have h : HasSum (fun n => bill H₀ v g (fun _ : Word L n => 1))
      (factor L v g * trace (projected H₀ v g)) := by
    simp only [bill_eq,weighted_one]
    simpa only [projected,mul_one] using!
      (trace_series (joiner H₀) (walk L v g) 1).mul_left (factor L v g)
  simp only [bill,mul_one] at h
  exact h.unique (hasSum_sum fun r _ => marginal hv hg r.val)

theorem bill_first (v g : ℝ) (q : Event L → ℝ) :
    HasSum (fun n => bill H₀ v g (line (n := n) q))
      (factor L v g * trace (projected H₀ v g * insertWeight v g q)) := by
  simp only [bill_eq,one_record,projected,← single_exp (walk_commute H₀ v g)]
  exact (corner_series _ _ _).mul_left _

theorem bill_cross (v g : ℝ) (q : Event L → ℝ) :
    HasSum (fun n => bill H₀ v g (pairScore (n := n) q))
      (factor L v g * trace (joiner H₀ * corner 0 (exp (scored v g q)))) := by
  simp only [bill_eq,two_record]
  exact (corner_series _ _ _).mul_left _

theorem bound (hv : 0 ≤ v) (hg : 0 ≤ g) (h : Oriented q) :
    ∃ m : ℝ, HasSum (fun n => bill H₀ v g (fun w : Word L n => line q w ^ 2)) m ∧
      m ≤ factor L v g * trace (projected H₀ v g * insertWeight v g (fun e => q e ^ 2)) := by
  have hp : 0 < (Fintype.card H₀:ℝ) := by positivity
  have hc := exp_sign (walk_symm L v g) (mark_skew v g h) (seal_symm H₀) hp
    (twice H₀) (walk_commute H₀ v g)
  have hs := (bill_first H₀ v g (fun e => q e ^ 2)).add ((bill_cross H₀ v g q).mul_left 2)
  refine ⟨_,?_,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0:ℝ) ≤ 2) (mul_nonpos_of_nonneg_of_nonpos (factor_pos L hv hg).le hc))⟩
  apply hs.congr_fun
  intro n
  simp only [bill,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  unfold pairScore
  ring

end Sweep.Current
