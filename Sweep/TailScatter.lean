module

public import Sweep.Frequency

/-! # Concentration persists when the expected mass is unchanged at a moving threshold -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem scatter_unit (hv : 0 ≤ v) (hg : 0 ≤ g) {f : Perm L → ℝ}
    (hf : ∀ σ, f σ ∈ Set.Icc (0:ℝ) 1) :
    scatter v g f ≤ avg v g f - (avg v g f)^2 := by
  rw [scatter_eq hv hg]
  exact sub_le_sub (avg_mono hv hg fun σ => by
    rw [sq]; exact mul_le_of_le_one_right (hf σ).1 (hf σ).2) le_rfl

theorem fixed_scatter (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ) :
    Tendsto (fun L => scatter v g (fraction (L := L) k)) atTop (𝓝 0) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun L hl =>
      le_antisymm (scatter_nonneg hv' hg' _) ?_)
    have ha : avg v g (fraction (L := L) 0) = 1 := zero_tail hv' hg' hl
    exact (scatter_unit hv' hg' (fraction_unit _)).trans (by rw [ha]; norm_num)
  | succ k ih =>
    have hu := (ih.const_mul 2).add ((freq_variance hv hg k).const_mul 2)
    simp only [mul_zero,add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => scatter_nonneg hv' hg' _) (fun L => ?_)
    have he : fraction (L := L) (k+1) =
        fun σ => fraction k σ - freq (k+1) σ :=
      funext fun σ => by rw [freq,← weighted_length]; ring
    rw [he]
    exact scatter_sub hv' hg' _ _

theorem fraction_anti (σ : Perm L) : Antitone (fun k => fraction k σ) := by
  intro a k hk
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  split_ifs <;> norm_num1
  omega

theorem step_scatter (hv : 0 ≤ v) (hg : 0 ≤ g) {a k : ℕ} (ha : a ≤ k) (L : ℕ) :
    scatter v g (fraction (L := L) k) ≤
      2 * scatter v g (fraction (L := L) a) + 2 * (tail v g a L - tail v g k L) := by
  let f := fun σ : Perm L => fraction a σ - fraction k σ
  have hf (σ) : f σ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (fraction_anti σ ha),
      (sub_le_self _ (fraction_unit k σ).1).trans (fraction_unit a σ).2⟩
  have ht : scatter v g f ≤ tail v g a L - tail v g k L :=
    (scatter_unit hv hg hf).trans ((sub_le_self _ (sq_nonneg _)).trans_eq (avg_sub _ _))
  have hh := scatter_sub hv hg (fraction a) f
  simp only [f,sub_sub_cancel] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ht zero_le_two) _)

end Sweep

