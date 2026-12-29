module

public import Sweep.LegTilt

/-! # Volume-free exponential moment of one physical label, with all closing permutations -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

def legCost (v g : ℝ) (i : Label L) :=
  (∑ σ, sewn (v*g) (changed v (amplified v) {i}) σ) / ((L^3).factorial * Z L v g)

theorem leg_series (v g : ℝ) (i : Label L) :
    HasSum (block v g (fun _ h => Real.exp (3 * activity {i} h.2.2))) (legCost v g i) := by
  rw [legCost,sum_div]
  unfold block
  simp only [History,Fintype.sum_prod_type]
  exact hasSum_sum fun σ _ => counted_mass v g {i} σ

theorem leg_bound (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Label L) :
    legCost v g i ≤ 2 * Real.exp (price v g) := by
  have h := tilt_one (mul_nonneg hv hg) hv (show 0 ≤ amplified v by unfold amplified; positivity) i
  have ht : (∑ σ, sewn (v*g) (fun _ : Label L => v) σ) = (L^3).factorial * Z L v g := by
    simp only [uniform_sewn,Z]
    exact (mul_div_cancel₀ _ (by positivity : ((L^3).factorial : ℝ) ≠ 0)).symm
  rw [ht] at h
  exact (div_le_iff₀ (mul_pos (by positivity) (Z_pos L hv hg))).mpr h

def legBill (h : History L n) := ∑ i : Label L, Real.exp (3 * activity {i} h.2.2)

theorem legBill_sum (v g : ℝ) (L : ℕ) :
    HasSum (block v g (L := L) (fun _ h => legBill h)) (∑ i : Label L, legCost v g i) := by
  have h := hasSum_sum (s := univ) fun i _ => leg_series v g (L := L) i
  refine h.congr_fun fun n => ?_
  simp only [block,legBill,mul_sum]
  exact sum_comm

theorem legBill_le (hv : 0 ≤ v) (hg : 0 ≤ g) (L : ℕ) :
    (∑ i : Label L, legCost v g i) ≤ ((L^3:ℕ):ℝ) * (2 * Real.exp (price v g)) := by
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s := univ) fun (i : Label L) _ => leg_bound hv hg i

end Kernel
end Sweep
