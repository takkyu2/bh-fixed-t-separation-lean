module

public import Sweep.TagLimit
public import Sweep.Limits

/-! # Consecutive canonical tails differ by the exact rooted-cycle share -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open Loops Mott.Tags

theorem zero_tail (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 0 < L) : tail v g 0 L = 1 := by
  refine (sum_congr rfl fun σ _ => ?_).trans (law_total L hv hg)
  have hf (j : Label L) : 0 < (orbit σ j).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Equiv.Perm.SameCycle.rfl⟩⟩
  have hq : (L:ℝ)^3 ≠ 0 := by positivity
  simp [fraction,hf,Label,hq]

theorem weighted_length (k : ℕ) (σ : Perm L) :
    fraction k σ - fraction (k+1) σ = countLength σ (k+1) / ((L^3:ℕ):ℝ) := by
  rw [fraction,fraction,← sub_div,← sum_sub_distrib,countLength]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : span σ j = (orbit σ j).card :=
    Fintype.card_subtype (fun x => σ.SameCycle j x)
  rw [he]
  split_ifs <;> first | exfalso; omega | norm_num

theorem tail_step (v : ℝ) (hg : 0 < g) (k L : ℕ) :
    tail v g (k+1) L = tail v g k L - exactShare g⁻¹ (v*g) (k+1) L := by
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm,← eq_sub_iff_add_eq]
  unfold exactShare share observable Mott.symTrace
  rw [Mott.partition_trace]
  simp only [tail,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sub,weighted_length,law,seam_eq v hg,Z_eq L v hg]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Sweep

