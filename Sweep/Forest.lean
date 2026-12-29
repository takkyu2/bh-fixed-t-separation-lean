module

public import Sweep.Reach

/-! # Exponential bound for rooted hyperedge sets by exposing one edge at a time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Cluster
set_option synthInstance.maxSize 512

variable {S Ω : Type} [DecidableEq S] [DecidableEq Ω]
  {X : Ω → Finset S} {A B D : Finset Ω} {R T : Finset S} {z : Ω} {x : S}


variable {w : Ω → ℝ}

def term (X : Ω → Finset S) (w : Ω → ℝ) (R : Finset S) (A : Finset Ω) : ℝ :=
  if Attached X R A then ∏ z ∈ A, w z else 0

def forest (X : Ω → Finset S) (w : Ω → ℝ) (R : Finset S) (D : Finset Ω) :=
  ∑ A ∈ D.powerset, term X w R A

def charge (X : Ω → Finset S) (w : Ω → ℝ) (z : Ω) : ℝ :=
  w z * Real.exp ((X z).card / 2)

def fee (X : Ω → Finset S) (w : Ω → ℝ) (D : Finset Ω) (x : S) : ℝ :=
  ∑ z ∈ D, if x ∈ X z then charge X w z else 0

def budget (X : Ω → Finset S) (w : Ω → ℝ) (R : Finset S) (D : Finset Ω) : ℝ :=
  ∑ x ∈ R, fee X w D x

omit [DecidableEq Ω] in
theorem fee_pos (hw : ∀ z, 0 ≤ w z) (D : Finset Ω) (x : S) : 0 ≤ fee X w D x :=
  sum_nonneg fun _ _ => by split; exact mul_nonneg (hw _) (Real.exp_pos _).le; exact le_rfl

omit [DecidableEq Ω] in
theorem fee_mono (hw : ∀ z, 0 ≤ w z) (h : B ⊆ D) (x : S) : fee X w B x ≤ fee X w D x :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by
    split; exact mul_nonneg (hw _) (Real.exp_pos _).le; exact le_rfl

theorem budget_erase (hw : ∀ z, 0 ≤ w z) (hz : z ∈ D) (hx : x ∈ R) (ht : x ∈ X z) :
    budget X w R (D.erase z) + charge X w z ≤ budget X w R D := by
  have hc : charge X w z ≤ ∑ y ∈ R, if y ∈ X z then charge X w z else 0 := by
    simpa only [ite_eq_left ht] using (single_le_sum
      (f := fun y => if y ∈ X z then charge X w z else 0)
      (fun i _ => by split; exact mul_nonneg (hw _) (Real.exp_pos _).le; exact le_rfl) hx)
  unfold budget fee
  refine (add_le_add_right hc _).trans_eq ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_erase_add _ _ hz

omit [DecidableEq Ω] in
theorem budget_expand (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w D x ≤ 1/2) (R T : Finset S) :
    budget X w (R ∪ T) D ≤ budget X w R D + (T.card:ℝ) / 2 := by
  have ht : budget X w T D ≤ (T.card:ℝ)/2 := by
    simpa only [budget,nsmul_eq_mul,mul_one_div] using
      sum_le_card_nsmul T (fee X w D) (1/2) (fun i _ => hf i)
  refine le_trans ?_ (add_le_add_right ht (budget X w R D))
  unfold budget
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => fee_pos hw _ _)

theorem forest_step (hw : ∀ z, 0 ≤ w z) (hz : z ∈ D) :
    forest X w R D ≤ forest X w R (D.erase z) + w z * forest X w (R ∪ X z) (D.erase z) := by
  unfold forest
  conv_lhs => rw [← insert_erase hz, sum_powerset_insert (notMem_erase _ _)]
  rw [mul_sum]
  apply add_le_add_right
  refine sum_le_sum fun A hA => ?_
  have hn : z ∉ A := fun h => notMem_erase _ _ (mem_powerset.mp hA h)
  by_cases h : Attached X R (insert z A)
  · rw [term,ite_eq_left h,term,ite_eq_left (attached_peel h),prod_insert hn]
  rw [term,ite_eq_right h]
  unfold term
  exact mul_nonneg (hw _) (by split; exact prod_nonneg fun _ _ => hw _; exact le_rfl)

omit [DecidableEq Ω] [DecidableEq S] in
theorem forest_stops (h : ¬∃ z ∈ D, ∃ x ∈ R, x ∈ X z) (w : Ω → ℝ) :
    forest X w R D = 1 := by
  unfold forest
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [term,attached_empty]
  intro A hA he
  apply ite_eq_right
  intro ha
  obtain ⟨z,hz,hh⟩ := attached_hit ha (nonempty_iff_ne_empty.mpr he)
  exact h ⟨z,mem_powerset.mp hA hz,hh⟩

theorem forest_le (hw : ∀ z, 0 ≤ w z) (D : Finset Ω) (hf : ∀ x, fee X w D x ≤ 1/2)
    (R : Finset S) : forest X w R D ≤ Real.exp (budget X w R D) := by
  induction D using Finset.strongInductionOn generalizing R with
  | _ D ih =>
    by_cases h : ∃ z ∈ D, ∃ x ∈ R, x ∈ X z
    · obtain ⟨z,hz,x,hx,ht⟩ := h
      have hf' : ∀ y, fee X w (D.erase z) y ≤ 1/2 :=
        fun y => (fee_mono hw (erase_subset _ _) y).trans (hf y)
      have ih' := ih _ (erase_ssubset hz) hf'
      refine (forest_step hw hz).trans ((add_le_add (ih' R)
        (mul_le_mul_of_nonneg_left ((ih' (R ∪ X z)).trans
          (Real.exp_le_exp.mpr (budget_expand hw hf' R (X z)))) (hw z))).trans ?_)
      refine le_trans ?_ (Real.exp_le_exp.mpr (budget_erase hw hz hx ht))
      rw [Real.exp_add,Real.exp_add]
      have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (charge X w z))
        (Real.exp_pos (budget X w R (D.erase z))).le
      unfold charge at he ⊢
      linarith only [he]
    rw [forest_stops h]
    exact Real.one_le_exp_iff.mpr (sum_nonneg fun _ _ => fee_pos hw _ _)

theorem root_le (hw : ∀ z, 0 ≤ w z) (D : Finset Ω) (hf : ∀ x, fee X w D x ≤ 1/2)
    (x : S) : forest X w {x} D ≤ Real.exp (1/2) := by
  refine (forest_le hw D hf _).trans (Real.exp_le_exp.mpr ?_)
  simpa only [budget,sum_singleton] using hf x

end Sweep.Cluster
