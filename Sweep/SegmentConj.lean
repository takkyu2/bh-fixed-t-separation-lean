module

public import Sweep.Segment

/-! # Transport of segments under relabeling and maximal excursion bounds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spray
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y : α} {I J : Finset α} {w : α → ℝ} {v : ℝ}


theorem Segment.map (hs : Segment f I) (τ : Perm α) :
    Segment (τ * f * τ⁻¹) (I.map τ.toEmbedding) := by
  constructor
  · intro i hi j hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    simpa [Perm.sameCycle_conj] using hs.along a ha b hb
  intro i hi hn j hj hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
  have he (i : α) : (τ * f * τ⁻¹) (τ.toEmbedding i) = τ.toEmbedding (f i) := by simp
  rw [he] at hn hm
  exact congrArg τ.toEmbedding
    (hs.exit a ha (fun h => hn (mem_map.mpr ⟨_,h,rfl⟩))
      b hb (fun h => hm (mem_map.mpr ⟨_,h,rfl⟩)))

variable [Fintype α]

theorem peak_conj_le (τ f : Perm α) (w : α → ℝ) :
    peak f (w ∘ τ) ≤ peak (τ * f * τ⁻¹) w := by
  apply peak_le
  intro I hi
  simpa only [sum_map,Function.comp_apply,coe_toEmbedding] using (hi.map τ).le w

theorem peak_conj (τ f : Perm α) (w : α → ℝ) :
    peak f (w ∘ τ) = peak (τ * f * τ⁻¹) w := by
  apply le_antisymm (peak_conj_le _ _ _)
  simpa [mul_assoc,Function.comp_def] using peak_conj_le τ⁻¹ (τ*f*τ⁻¹) (w ∘ τ)

theorem peak_zero (f : Perm α) : peak f (fun _ => 0) = 0 := by
  exact le_antisymm (peak_le fun _ _ => by simp) (peak_pos _ _)

theorem peak_rev (f : Perm α) (u w : α → ℝ) :
    peak f (fun i => u i - w i) = peak f (fun i => w i - u i) := by
  unfold peak
  congr 1
  funext I
  rw [sum_sub_distrib,sum_sub_distrib,sub_sq_comm]

theorem peak_mass (f : Perm α) (hw : ∀ i, 0 ≤ w i) : peak f w ≤ (∑ i, w i)^2 :=
  peak_le fun I _ => pow_le_pow_left₀ (sum_nonneg fun i _ => hw i)
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => hw i) _

theorem peak_two (f : Perm α) (u w y : α → ℝ) :
    peak f (fun i => u i - y i) ≤
      2*(peak f (fun i => u i - w i) + peak f (fun i => w i - y i)) := by
  apply peak_le
  intro I hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (hi.le (fun i => u i - w i)) (hi.le (fun i => w i - y i))) zero_le_two)
  simp only [sum_sub_distrib]
  linarith only [sq_nonneg ((∑ i ∈ I, u i)-2*(∑ i ∈ I, w i)+(∑ i ∈ I, y i))]

theorem peak_three (f : Perm α) (u w y z : α → ℝ) :
    peak f (fun i => u i - w i) ≤ 3*(peak f (fun i => y i - z i) +
      (peak f (fun i => u i - y i) + peak f (fun i => w i - z i))) := by
  apply peak_le
  intro I hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (hi.le (fun i => y i - z i)) (add_le_add (hi.le (fun i => u i - y i))
      (hi.le (fun i => w i - z i)))) (by norm_num : (0:ℝ) ≤ 3))
  simp only [sum_sub_distrib]
  generalize (∑ j ∈ I, u j) = a
  generalize (∑ j ∈ I, w j) = b
  generalize (∑ j ∈ I, y j) = c
  generalize (∑ j ∈ I, z j) = d
  linarith only [sq_nonneg (c-d-(a-c)),sq_nonneg (c-d-(d-b)),sq_nonneg (a-c-(d-b))]

end Mott.Spray
