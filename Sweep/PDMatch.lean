module

public import Sweep.PDAtoms
public import Sweep.SampleResult

/-! # Cycle moments of the canonical gas and the finite Ewens count -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open PD3 MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {k r : ℕ}

open Ewens
theorem ranked_count (hd : ∀ i, 2 ≤ d i) (σ : Perm L) :
    (Mott.unif (PD3.Draw d → Label L)).eval (fun Y => Mott.flag (Mott.Marks.aligned d σ Y)) =
      mixed d (ranked σ) := by
  rw [Mott.Marks.eval_aligned,mixed]
  refine prod_congr rfl fun i _ => ?_
  have h : 0 < d i := by have := hd i; omega
  rw [Mott.Marks.eval_row σ h,(ranked_power σ h).tsum_eq]
  rfl

def summed (v g : ℝ) (e : Fin r ≃ PD3.Draw d) (L : ℕ) :=
  ∑ ρ ∈ choices (proj d) univ, nextLaw v g (e.symm.permCongr ρ) L

theorem summed_gap (hv : 0 ≤ v) (hg : 0 ≤ g) (hd : ∀ i, 2 ≤ d i)
    (e : Fin r ≃ PD3.Draw d) (L : ℕ) [NeZero L] :
    |summed v g e L - avg v g (fun σ : Perm L => mixed d (ranked σ))| ≤
      (r:ℝ)^2 * ((((L^2:ℕ):ℝ)+1)/(L^3:ℕ)) := by
  have he : summed v g e L =
      avg v g (fun σ : Perm L => ∑ ρ ∈ choices (proj d) univ,
        Mott.Marks.score (L^2) (e.symm.permCongr ρ) σ) := by
    simp only [summed,nextLaw_eq,succession,avg,mul_sum]
    exact sum_comm
  have hb := avg_close hv hg (L := L) fun σ => Mott.Marks.block_score hd e (L^2) σ
  rw [avg_const hv hg] at hb
  simp only [he,← ranked_count hd]
  exact hb

theorem summed_error (r : ℕ) :
    Tendsto (fun L : ℕ => (r:ℝ)^2 * ((((L^2:ℕ):ℝ)+1)/(L^3:ℕ))) atTop (𝓝 0) := by
  have ha : Tendsto (fun L : ℕ => 1 / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((ha.add (small_volume_term 1)).const_mul ((r:ℝ)^2))
  rw [add_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [Nat.cast_pow]
  field_simp

def SuccessorLaw (v g : ℝ) := ∀ r : ℕ, ∀ τ : Equiv.Perm (Fin r),
  Tendsto (nextLaw v g τ) atTop (𝓝 ((θminus v g)^r / r.factorial))

theorem mixed_limit (hv : 0 ≤ v) (hg : 0 ≤ g) (hs : SuccessorLaw v g) (hd : ∀ i, 2 ≤ d i) :
    Tendsto (fun L => avg v g (fun σ : Perm L => mixed d (ranked σ))) atTop
      (𝓝 (∫ u, mixed d (fun j => θminus v g * pd u j) ∂sticks)) := by
  let r := Fintype.card (PD3.Draw d)
  let e : Fin r ≃ PD3.Draw d := (Fintype.equivFin _).symm
  have ht : Tendsto (summed v g e) atTop
      (𝓝 (∫ u, mixed d (fun j => θminus v g * pd u j) ∂sticks)) := by
    rw [ranked_moment _ (d := d) (fun i => lt_of_lt_of_le (by decide) (hd i))]
    have hh := tendsto_finsetSum (choices (proj d) univ)
      (fun ρ _ => hs r (e.symm.permCongr ρ))
    rw [sum_const,nsmul_eq_mul] at hh
    have he (x : ℝ) : x * ((θminus v g)^r / (r.factorial:ℝ)) =
        (θminus v g)^r * (x / (r.factorial:ℝ)) := by ring
    rw [he] at hh
    exact hh
  have hb := summed_error r
  have hu := ht.add hb
  have hl := ht.sub hb
  rw [add_zero] at hu
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : NeZero L := ⟨hL.ne'⟩
    have h := abs_le.mp (summed_gap hv hg hd e L)
    linarith only [h]

end Sweep
