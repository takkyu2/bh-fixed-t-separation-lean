module

public import Sweep.EarlySolo

/-! # The early-stop charge is controlled by the short-cycle fraction and the collision probability -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


theorem tiny_sum (f : Perm α) (n : ℕ) (q : α → ℝ) :
    ∑ x, tinyCharge f n q x ≤ n * self q f := by
  have ha : (loops f).biUnion id = univ := eq_univ_of_forall fun x =>
    mem_biUnion.mpr ⟨_,listed f x,own f x⟩
  have hd : (loops f : Set (Finset α)).PairwiseDisjoint id := by
    intro C hc B hb h
    exact disjoint_left.mpr fun _ hx hy => h ((identify hc hx).symm.trans (identify hb hy))
  rw [← ha,sum_biUnion hd,self,mul_sum]
  refine sum_le_sum fun C hC => ?_
  have he (x) (hx : x ∈ C) : tinyCharge f n q x = flag (#C ≤ n) * cost q C := by
    rw [tinyCharge,identify hC hx]
  simp only [id_eq]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  by_cases h : #C ≤ n
  · rw [flag_one h,one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (cost_nonneg _ _)
  rw [flag_zero h,zero_mul,mul_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _ _)

theorem spray_linear (hr : ∀ x, S.p x = r) (q : α → ℝ) :
    S.law.eval (fun u => ∑ x ∈ marks u, q x) = r * ∑ x, q x := by
  have he (u : Toss α) : (∑ x ∈ marks u, q x) = ∑ x, flag (x ∈ marks u) * q x := by
    rw [← univ_inter (marks u),← filter_mem_eq_inter,sum_filter]
    simp [flag,ite_mul]
  simp only [he,Weighted.eval_sum,Weighted.eval_right,← Weighted.event_flag,spray_mark,hr,
    ← mul_sum]

theorem early_average (hr : ∀ x, S.p x = r) (hp : 0 ≤ r) (hγ : 0 < γ)
    (f : Perm α) (n : ℕ) (q : α → ℝ) :
    S.law.eval (fun u => earlyTotal f (marks u) n q) ≤ r*n*self q f +
      γ * S.law.eval (fun u => arcPower f (marks u) q ^ 2) +
      γ⁻¹ * (Fintype.card α * (n:ℝ) * r^2) := by
  have hh (u : Toss α) : earlyTotal f (marks u) n q ≤
      (∑ x ∈ marks u, tinyCharge f n q x) + γ * arcPower f (marks u) q ^ 2 +
      γ⁻¹ * flag (collision f (marks u) n) := by
    rw [add_assoc]
    refine (early_local f n q u).trans (add_le_add le_rfl ?_)
    simpa only [one_mul,one_pow,mul_one] using
      indicator_young hγ (collision f (marks u) n) (arcPower f (marks u) q) 1
  refine (S.law.eval_mono fun u _ => hh u).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,← Weighted.event_flag,
    spray_linear S hr,mul_assoc r]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (tiny_sum _ _ _) hp) le_rfl)
    (mul_le_mul_of_nonneg_left (collision_law S hr _ _) (by positivity))

end Mott.Wind.Resolvent
