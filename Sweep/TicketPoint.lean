module

public import Sweep.TicketPeriod
public import Sweep.MassMoments

/-! # Returning from the auxiliary mesh to the actual fixed-parameter observables -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

def area_error (v g b : ℝ) (L : ℕ) :=
  avg v g (fun σ : Perm L => |fraction (L^2) σ - b|)

theorem ticket_mass (k : ℕ) (σ : Perm L) : Mott.Marked.mass k σ = fraction k σ := by
  unfold fraction Mott.Marked.mass
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold Mott.flag Mott.Long
  rw [show Mott.orbit σ i = orbit σ i from rfl]
  split_ifs <;> rfl

theorem distinct_gram (hL : 3 ≤ L) (σ : Perm L) :
    pair σ ≤ Mott.Tip.gramMass σ := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  rw [Mott.Tip.gramMass,Mott.tag_eq hn,le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
  change Mott.pair σ * _ ≤ _
  linarith only [Mott.pair_le_one hn σ]

theorem thermal_avg (v : ℝ) (hg : 0 < g) (f : Perm L → ℝ) :
    Mott.Marked.thermalMean L g⁻¹ (v*g) f = avg v g f := by
  simp only [avg,Mott.Marked.thermalMean,law_eq v hg]

theorem error_le (hv : 0 ≤ v) (hg : 0 ≤ g) {k : ℕ} (hk : k ≤ L^2) (b : ℝ) :
    avg v g (fun σ : Perm L => |fraction k σ - b|) ≤
      area_error v g b L + (tail v g k L - tail v g (L^2) L) := by
  change _ ≤ avg v g (fun σ : Perm L => |fraction (L^2) σ - b|) +
    (avg v g (fraction k) - avg v g (fraction (L^2)))
  rw [← avg_sub,← avg_add]
  refine avg_mono hv hg fun σ => ?_
  have h := abs_sub_le (fraction k σ) (fraction (L^2) σ) b
  rw [abs_of_nonneg (sub_nonneg.mpr (fraction_anti σ hk)),add_comm] at h
  exact h

theorem actual_budget (hv : 0 ≤ v) (hg : 0 < g) {C k : ℕ} {c b δ Z : ℝ}
    (hL : 3 ≤ L) (hk : k ≤ L^2) (hb : 0 ≤ b)
    (h : Mott.Marked.thermal_bound L C k g⁻¹ (Mott.beta (2*v/g) g⁻¹) c b δ Z) :
    2*b*P₂ v g L ≤ Mott.Marked.budget (L^3) C (L^2) c b δ Z δ (tail v g k L)
      (tail v g (L^2) L) (area_error v g b L + (tail v g k L - tail v g (L^2) L)) := by
  rw [exchange_time v hg] at h
  unfold Mott.Marked.thermal_bound at h
  rw [thermal_avg v hg,← tail_eq v hg,← tail_eq v hg,thermal_avg v hg] at h
  simp only [ticket_mass] at h
  have hl : P₂ v g L ≤ avg v g Mott.Tip.gramMass := avg_mono hv hg.le (distinct_gram hL)
  refine ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*b)).trans h).trans ?_
  unfold Mott.Marked.budget
  exact add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (error_le hv hg.le hk b) _) zero_le_two) _) _

end Sweep
