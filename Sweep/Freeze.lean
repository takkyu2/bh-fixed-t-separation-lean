module

public import Sweep.Identities
public import Sweep.ColdSelf
public import Sweep.Ceilings

/-! # Exponential suppression of both kinds of winding in the right region -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem sum_crossing_bound (σ : Perm L) (w : Word L n) (i : Axis) :
    (W w i:ℝ)^2 ≤ (L^3:ℕ) * ∑ A ∈ cycles σ, (WC w i A:ℝ)^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq (cycles σ) (fun _ => (1:ℝ)) (fun A => (WC w i A:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← Int.cast_sum,turns] at hh
  have hc : (cycles σ).card ≤ L^3 :=
    card_image_le.trans (by simp [Label])
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem total_vs_I (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (L : ℕ) :
    0 ≤ total v g i L ∧ total v g i L ≤ (L^3:ℕ) * I v g i L := by
  have hs := block_summable hv hg (L := L) (fun _ h => Mott.Wind.selfTerm i h)
    (fun _ h => (Mott.Wind.pointwise i h).1)
  have ht := block_summable hv hg (L := L) (fun _ h => (W h.2.2 i:ℝ)^2)
    (fun n h => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_wind _ _) 2).trans (Mott.index_four n).2)
  refine ⟨tsum_nonneg (fun _ => sum_nonneg fun h _ =>
    mul_nonneg (mass_nonneg hv hg h) (sq_nonneg _)),?_⟩
  rw [I,← tsum_mul_left]
  refine ht.tsum_le_tsum (fun n => ?_) (hs.mul_left _)
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_crossing_bound h.1 h.2.2 i) (mass_nonneg hv hg h)

def freezeCost : ℝ := 2*800*(40^9 * (9:ℕ).factorial) *
  (Mott.Catalogue.comparison * Real.exp (1/2))

theorem freeze_pos : 0 < freezeCost := by
  have := Mott.Catalogue.comparison_pos
  unfold freezeCost
  positivity

theorem absorb_polynomial (hl : 3 ≤ L) :
    (1 + ((L^3:ℕ):ℝ)) * Mott.Short.collapse L ≤ freezeCost * Real.exp (-(L:ℝ)/40) := by
  let a := Mott.Catalogue.comparison * Real.exp (1/2)
  have ha : 0 < a := mul_pos Mott.Catalogue.comparison_pos (Real.exp_pos _)
  have hx : (1:ℝ) ≤ (L:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have he : (L:ℝ)^9 ≤ (40^9 * (9:ℕ).factorial) * Real.exp (L/40) := by
    have hu := Real.pow_div_factorial_le_exp ((L:ℝ)/40) (by positivity) 9
    rw [div_pow] at hu
    field_simp at hu
    linarith only [hu]
  rw [Mott.Short.collapse,Nat.cast_pow]
  calc
    _ ≤ (2*(L:ℝ)^3) * (L^3 * (800 * Real.exp (-(L:ℝ)/20)) * (L^3 * a)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2*800*(L:ℝ)^9*a * Real.exp (-(L:ℝ)/20) := by ring
    _ ≤ 2*800*((40^9 * (9:ℕ).factorial) * Real.exp (L/40))*a * Real.exp (-(L:ℝ)/20) := by
      gcongr
    _ = freezeCost * Real.exp (-(L:ℝ)/40) := by
      rw [show -(L:ℝ)/40 = L/40 + (-(L:ℝ)/20) by ring,Real.exp_add]
      unfold freezeCost a
      ring

theorem frozen_windings :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ g ≥ 480*v, ∀ L : ℕ, 3 ≤ L → ∀ i,
      0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
      I v g i L + total v g i L ≤ freezeCost * Real.exp (-(L:ℝ)/40) := by
  obtain ⟨δ,B,hδ,_,h⟩ := Mott.Short.collapse_for_small
  refine ⟨max (2^45) (max B δ⁻¹),le_max_left _ _,?_⟩
  intro v hv g hg L hL i
  obtain ⟨hv,hB,hg'⟩ := (max_le_iff.mp hv).imp_right max_le_iff.mp
  have hp : 0 < g := by linarith
  have h₁ : 1 ≤ g := by linarith
  have ht : v*g*(g⁻¹)^2 ≤ 1/480 := by field_simp; linarith
  have hr : g⁻¹ ≤ δ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) (hg'.trans (by linarith : v ≤ g))
  have hi : I v g i L ≤ Mott.Short.collapse L := by
    rw [I_eq v hp]
    exact h _ (inv_pos.mpr hp).le hr _ (hB.trans
      (le_mul_of_one_le_right (by linarith) h₁)) ht L hL i
  obtain ⟨hn,hu⟩ := total_vs_I (by linarith : 0 ≤ v) hp.le i L
  refine ⟨?_,hn,(add_le_add hi (hu.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)))).trans ?_⟩
  · rw [I_eq v hp]
    exact Mott.Wind.I_nonneg _ (inv_pos.mpr hp).le (mul_nonneg (by linarith) hp.le) i
  simpa only [add_mul,one_mul] using absorb_polynomial hL

end Sweep
