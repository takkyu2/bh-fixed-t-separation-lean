module

public import Sweep.Scatter

/-! # The variance of a fixed cycle-length frequency tends to zero -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Loops Mott.Tags

def freq (k : ℕ) (σ : Perm L) := countLength σ k / ((L^3:ℕ):ℝ)

theorem freq_unit (k : ℕ) (σ : Perm L) : freq k σ ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
    (by simp [Label])

theorem avg_freq (v : ℝ) (hg : 0 < g) (k L : ℕ) :
    avg v g (freq (L := L) k) = exactShare g⁻¹ (v*g) k L := by
  unfold exactShare share observable Mott.symTrace
  rw [Mott.partition_trace]
  simp only [avg,freq,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [law,seam_eq v hg,Z_eq L v hg]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem second_freq (v : ℝ) (hg : 0 < g) (k L : ℕ) :
    avg v g (fun σ : Perm L => freq k σ ^ 2) = offExact g⁻¹ (v*g) k L +
      (k:ℝ) / ((L^3:ℕ):ℝ) * avg v g (freq (L := L) k) := by
  unfold offExact offShare Mott.Tags.offDiag Mott.symTrace
  rw [Mott.partition_trace]
  simp only [avg,freq,sum_div,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [law,seam_eq v hg,Z_eq L v hg]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem freq_variance (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ) :
    Tendsto (fun L => scatter v g (freq (L := L) (k+1))) atTop (𝓝 0) := by
  have hg' : 0 < g := by linarith
  have hv' : 0 ≤ v := by linarith
  have ht : Tendsto (fun L : ℕ => ((k+1:ℕ):ℝ) / ((L^3:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop
      (by decide : (3:ℕ) ≠ 0))).const_div_atTop _
  refine tendsto_order.2 ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (scatter_nonneg hv' hg'.le _),?_⟩
  intro η hη
  filter_upwards [strong_off hv hg k (half_pos hη),
    ht.eventually (gt_mem_nhds (half_pos hη))] with L h₁ h₂
  have he : avg v g (freq (L := L) (k+1)) ≤ 1 :=
    (avg_mono hv' hg'.le (h := fun _ => 1) fun σ => (freq_unit _ σ).2).trans_eq
      (avg_const hv' hg'.le _ _)
  have hb := mul_le_of_le_one_right
    (by positivity : 0 ≤ ((k+1:ℕ):ℝ) / ((L^3:ℕ):ℝ)) he
  rw [scatter_eq hv' hg'.le,second_freq v hg',avg_freq v hg']
  rw [avg_freq v hg'] at hb
  linarith only [h₁,h₂,hb]

end Sweep

