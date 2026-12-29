module

public import Sweep.Harris
public import Sweep.GeoStar

/-! # Collapsing repeated independent marks on each bond -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Bits
set_option synthInstance.maxSize 512

variable {E : Type} [DecidableEq E] {w : E → ℝ} {D A B : Finset E} {z : E}
  {f g : Finset E → ℝ}

variable {Y : Type} [DecidableEq Y] (X : E → Y)
open Sweep.Geo

def group (D : Finset E) (y : Y) := D.filter (fun z => X z = y)
def project (w : E → ℝ) (D : Finset E) (y : Y) :=
  1 - ∏ z ∈ group X D y, (1-w z)

def indicator (D : Finset E) (U : Finset Y) (y : Y) (C : Finset E) :=
  mask (y ∈ U) y ((C ∩ D).image X)

omit [DecidableEq E] in
theorem proj_valid (hw : Valid w) (D : Finset E) : Valid (project X w D) := by
  intro y
  have ht (e : E) : 0 ≤ 1-w e := sub_nonneg.mpr (hw e).2
  unfold project
  exact ⟨sub_nonneg.mpr (prod_le_one₀ (fun e _ => ht e)
    (fun e _ => sub_le_self 1 (hw e).1)),sub_le_self _ (prod_nonneg fun e _ => ht e)⟩

theorem hit_iff (D C : Finset E) (y : Y) :
    y ∈ (C ∩ D).image X ↔ ∃ z ∈ group X D y, z ∈ C := by
  simp only [mem_image,group,mem_filter,mem_inter]
  exact exists_congr fun _ => by tauto

theorem indicator_reads (D : Finset E) (U : Finset Y) (y : Y) :
    Reads (group X D y) (indicator X D U y) := by
  intro A B he
  apply mask_local
  intro z hz
  rw [mem_singleton.mp hz,hit_iff,hit_iff]
  exact exists_congr fun i => and_congr_right (fun hi => he _ hi)

theorem absent (w : E → ℝ) (D : Finset E) :
    avg w D (fun C => if C = ∅ then 1 else 0) = ∏ e ∈ D, (1-w e) := by
  simp [avg,mass,mul_ite]

theorem indi_prob (w : E → ℝ) (D : Finset E) (U : Finset Y) (y : Y) :
    avg w D (indicator X D U y) = if y ∈ U then project X w D y else 1 - project X w D y := by
  let F := group X D y
  let g : Finset E → ℝ := fun C => if C = ∅ then 1 else 0
  have he (C : Finset E) (hc : C ⊆ F) : y ∈ (C ∩ D).image X ↔ C ≠ ∅ := by
    rw [hit_iff,← nonempty_iff_ne_empty]
    exact ⟨fun ⟨z,_,hz⟩ => ⟨z,hz⟩,fun ⟨z,hz⟩ => ⟨z,hc hz,hz⟩⟩
  rw [(indicator_reads X D U y).restrict _ (filter_subset _ _)]
  by_cases hy : y ∈ U
  · have hp : avg w F (fun C => indicator X D U y C + g C) = avg w F (fun _ => 1) := by
      refine avg_congr fun C hc => ?_
      by_cases hx : C = ∅ <;> simp [indicator,mask,g,hy,he C hc,hx]
    rw [avg_add,avg_const] at hp
    rw [ite_eq_left hy,project,← absent]
    exact eq_sub_of_add_eq hp
  rw [ite_eq_right hy,project,sub_sub_cancel,← absent]
  exact avg_congr fun C hc => by simp [indicator,mask,hy,he C hc]

variable [Fintype Y]

theorem atom (w : E → ℝ) (D : Finset E) (U : Finset Y) :
    avg w D (fun C => ∏ y, indicator X D U y C) = mass (project X w D) univ U := by
  rw [Bits.product _ _ _ (group X D) (indicator X D U) (fun y _ => indicator_reads _ _ _ _) ?_]
  · exact prod_congr rfl fun y _ => indi_prob X _ _ _ _
  intro y _ z _ h
  exact disjoint_left.mpr fun e he he' => h
    ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2)

theorem collect (w : E → ℝ) (D : Finset E) (F : Finset Y → ℝ) :
    avg w D (fun C => F (C.image X)) = avg (project X w D) univ F := by
  have he (C : Finset E) (hc : C ⊆ D) :
      F (C.image X) = ∑ U ∈ (univ : Finset Y).powerset,
        (∏ y, indicator X D U y C) * F U := by
    rw [sum_eq_single_of_mem (C.image X) (mem_powerset.mpr (subset_univ _))]
    · have ht : ∏ y, indicator X D (C.image X) y C = 1 := by
        refine prod_eq_one fun y _ => mask_one ?_
        rw [inter_eq_left.mpr hc]
      rw [ht,one_mul]
    intro U _ hU
    have ht : ∃ y, ¬ (y ∈ C.image X ↔ y ∈ U) :=
      by by_contra! hs; exact hU (Finset.ext hs).symm
    obtain ⟨y,hy⟩ := ht
    rw [prod_eq_zero (mem_univ y) (by
      unfold indicator mask
      rw [inter_eq_left.mpr hc,ite_eq_right hy]),zero_mul]
  rw [avg_congr he,avg_sum _ _ _ (fun U C => (∏ y, indicator X D U y C) * F U)]
  exact sum_congr rfl fun U _ => by rw [avg_right,atom]

theorem two_ninths (hw : ∀ z, 0 ≤ w z) (h : ∀ y, ∑ z ∈ group X D y, w z ≤
    2*Real.log (9/7)) (F : Finset Y → ℝ) (hm : Monotone F) :
    avg (kept w) D (fun C => F (C.image X)) ≤ avg coin univ F := by
  rw [collect]
  refine param_mono (proj_valid X (kept_valid hw) _) coin_valid ?_ hm
  intro y _
  have hh : Real.exp (-(∑ z ∈ group X D y, w z)/2) ≤ ∏ z ∈ group X D y, (1-kept w z) := by
    rw [← sum_neg_distrib, sum_div,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun z _ => by rw [neg_div]; exact vacant hw z)
  have he := (Real.exp_le_exp.mpr (show -Real.log (9/7) ≤ -(∑ z ∈ group X D y, w z)/2 by
    linarith [h y])).trans hh
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 9/7)] at he
  unfold project coin p
  linarith

end Sweep.Bits
