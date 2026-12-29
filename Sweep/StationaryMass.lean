module

public import Sweep.FixedLabel
public import Sweep.Limits

/-! # Strict upper bound below unit mass for all finite parameters -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Kernel

theorem fixed_orbit {i : Label L} {σ : Perm L} (h : σ i = i) :
    orbit σ i = {i} := by
  ext j
  simp only [orbit,mem_filter,mem_singleton,mem_univ,true_and]
  refine ⟨fun he => ?_, fun h => h ▸ Equiv.Perm.SameCycle.rfl⟩
  obtain ⟨m,rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ,Equiv.Perm.mul_apply,h,ih]

theorem one_mass (hl : 3 ≤ L) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    tail v g 1 L ≤ 1 - reserve v g := by
  have hh (i : Label L) :
      (∑ σ : Perm L, law v g σ * if 1 < (orbit σ i).card then (1:ℝ) else 0) ≤
        1 - reserve v g := by
    rw [le_sub_iff_add_le]
    refine le_trans (add_le_add_right (fixed_chance i hv hg) _) ?_
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum fun σ _ => ?_) (law_total L hv hg).le
    by_cases h : σ i = i
    · simp [h,fixed_orbit h]
    simp only [ite_eq_right h,add_zero]
    split
    · simp
    simpa using law_nonneg hv hg σ
  have hp : 0 < ((L^3:ℕ):ℝ) := by positivity
  simp only [tail,fraction,← mul_div_assoc,mul_sum,← sum_div]
  rw [div_le_iff₀ hp,sum_comm]
  refine le_trans (sum_le_sum fun i _ => hh i) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem incomplete (hv : 0 ≤ v) (hg : 0 ≤ g) :
    θplus v g ≤ 1 - reserve v g ∧ 1 - reserve v g < 1 := by
  refine ⟨?_,sub_lt_self _ (reserve_pos v g)⟩
  have hh : BddBelow (Set.range fun k => limsup (tail v g k) atTop) :=
    ⟨0,Set.forall_mem_range.mpr fun k => (tail_limit_nonneg hv hg k).trans (tail_order hv hg k)⟩
  refine (ciInf_le hh 1).trans ?_
  exact limsup_le_of_le (tail_lower hv hg 1).isCoboundedUnder_le
    ((eventually_ge_atTop 3).mono fun _ hL => one_mass hL hv hg)

end Sweep
