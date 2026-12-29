module

public import Sweep.ThreadSum
public import Sweep.Domination

/-! # Exponential counting of true hops on selected labels -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def visit (A : Finset (Label L)) (e : Event L) : ℝ :=
  e.elim 0 fun p => if p.2 ∈ A then 1 else 0

def activity (A : Finset (Label L)) (w : Word L n) : ℝ := ∑ j, visit A (w j)

def amplified (v : ℝ) := v * Real.exp 3

def counted (v g : ℝ) (A : Finset (Label L)) :=
  cloud L (v*g) (changed v (amplified v) A) + shift L v g • (1 : Matrix (Config L) (Config L) ℝ)

theorem hit_formula (x y : Config L) (i : Label L) (c : ℝ) :
    hit c i x y = ∑ e : Edge L,
      if x i = src e ∧ Function.update x i (dst e) = y then c else 0 := by
  have hh (e : Edge L) : (∀ j, j ≠ i → x j = y j) ∧ Mott.src e = x i ∧ Mott.dst e = y i ↔
        x i = src e ∧ Function.update x i (dst e) = y := by
    constructor
    · rintro ⟨h,h₁,h₂⟩
      refine ⟨h₁.symm,funext fun j => ?_⟩
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact h₂
      simp [hj,h j hj]
    rintro ⟨h,rfl⟩
    exact ⟨fun _ hj => by simp [hj],h.symm,by rw [Function.update_self]; rfl⟩
  simp only [hit,Mott.cubicRates,Mott.traffic,Matrix.sum_apply,single_apply,ite_sum_zero,← ite_and,hh]

theorem counted_action (v g : ℝ) (A : Finset (Label L)) (x : Config L) (f : Config L → ℝ) :
    ∑ y, counted v g A x y * f y =
      ∑ e : Event L, rate v g x e * Real.exp (3 * visit A e) * f (advance x e) := by
  have he : interactions x = pairs x := by
    have hh (a) : population x a = (occ x a : ℝ) := by
      change _ = (Mott.number (Mott.occupation x) a : ℝ)
      simp [population,Mott.number_eq_sum]
    simp only [interactions,pairs,hh]
  have ha : (∑ y, (∑ i, hit (changed v (amplified v) A i) i x y) * f y) =
      ∑ p : Edge L × Label L,
        rate v g x (some p) * Real.exp (3 * visit A (some p)) * f (advance x (some p)) := by
    simp only [hit_formula,sum_mul,ite_and,ite_mul,zero_mul]
    rw [sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : x i = src e <;> by_cases hi : i ∈ A <;>
      simp [h,hi,rate,advance,visit,changed,amplified]
  simp only [counted,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    cloud,of_apply,he,sub_mul,add_mul,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
    sum_add_distrib,sum_sub_distrib,Fintype.sum_ite_eq,ha,Fintype.sum_option]
  simp only [rate,visit,advance,Option.elim_none,mul_zero,Real.exp_zero,mul_one]
  ring

end Kernel
end Sweep
