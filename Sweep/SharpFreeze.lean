module

public import Sweep.WireMesh
public import Sweep.Freeze
public import Sweep.SharpRight

/-! # Exponential decay of both winding moments at the sharp sufficient cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem absorb_power {c : ℝ} (hc : 0 < c) (k : ℕ) (L : ℕ) :
    (L:ℝ)^k ≤ (k.factorial / c^k) * Real.exp (c*L) := by
  have hh := Real.pow_div_factorial_le_exp (c*L) (by positivity) k
  rw [mul_pow,div_le_iff₀ (by positivity)] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,mul_comm (k.factorial:ℝ)]
  exact hh

def budget (m : ℕ) :=
  2*(240000 * ((m+1:ℕ):ℝ)^5 * Mott.Catalogue.comparison +
    Mott.Catalogue.comparison * Real.exp (1/2))

theorem budget_pos (m : ℕ) : 0 < budget m := by
  have := Mott.Catalogue.comparison_pos
  unfold budget
  positivity

theorem wire_poly (hl : 19 ≤ L) (R m : ℕ) :
    (1 + ((L^3:ℕ):ℝ)) * Mott.Short.shutdown R L m ≤
      budget m * (L:ℝ)^21 * Mott.Book.fall R L := by
  have hp := Mott.Catalogue.comparison_pos
  have hf := Mott.Book.fall_pos R L
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hx : (1:ℝ) ≤ (L:ℝ)^3 := one_le_pow₀ hL
  have he : (L:ℝ)^3 ≤ (L:ℝ)^15 := pow_le_pow_right₀ hL (by decide)
  rw [Mott.Short.shutdown,Mott.Short.volume,Nat.cast_pow]
  calc
    _ ≤ (2*(L:ℝ)^3) * (L^3 * Mott.Book.fall R L *
        (240000 * (((m+1:ℕ):ℝ)*L^3)^5 * Mott.Catalogue.comparison +
          L^15 * (Mott.Catalogue.comparison * Real.exp (1/2)))) := by
      gcongr
      linarith
    _ = _ := by unfold budget; ring

theorem wire_decay (R m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, 19 ≤ L →
      (1 + ((L^3:ℕ):ℝ)) * Mott.Short.shutdown R L m ≤
        A * Real.exp (-(Geo.toll R/28) * L) := by
  let c := Geo.toll R/28
  have hc : 0 < c := div_pos (Geo.toll_pos _) (by norm_num)
  have hm := budget_pos m
  refine ⟨budget m * ((21:ℕ).factorial / c^21), by positivity,?_⟩
  intro L hl
  refine (wire_poly hl R m).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb_power hc 21 L)
    hm.le) (Mott.Book.fall_pos _ _).le).trans_eq ?_
  rw [← mul_assoc,mul_assoc (budget m * _),Mott.Book.fall,← Real.exp_add]
  unfold c
  ring_nf

theorem sharp_windings :
    ∃ v₀ c : ℝ, 2^45 ≤ v₀ ∧ 0 < c ∧ ∀ v ≥ v₀, ∀ g ≥ 2*v/Real.log (9/7),
      ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
      0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
      I v g i L + total v g i L ≤ A * Real.exp (-c * L) := by
  obtain ⟨R,hR⟩ := Geo.choose_radius
  obtain ⟨δ,B,hδ,_,h⟩ := Mott.Short.sharp_shutdown hR
  refine ⟨max (2^45) (max B δ⁻¹),Geo.toll R/28,le_max_left _ _,div_pos (Geo.toll_pos _)
    (by norm_num),?_⟩
  intro v hv g hg
  obtain ⟨hv,hB,hg'⟩ := (max_le_iff.mp hv).imp_right max_le_iff.mp
  have hv' : 0 < v := by linarith
  have h₁ := right_ge hv'.le hg
  have hp := hv'.trans_le h₁
  have hr : g⁻¹ ≤ δ := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) (hg'.trans h₁)
  obtain ⟨m,hm⟩ := h _ (inv_pos.mpr hp).le hr _ (hB.trans
    (le_mul_of_one_le_right hv'.le (by linarith))) (right_scale hv' hg)
  obtain ⟨A,hA,hf⟩ := wire_decay R m
  refine ⟨A,hA,?_⟩
  intro L hl i
  have hi : I v g i L ≤ Mott.Short.shutdown R L m := by rw [I_eq v hp]; exact hm L hl i
  obtain ⟨hn,hu⟩ := total_vs_I hv'.le hp.le i L
  refine ⟨?_,hn,(add_le_add hi (hu.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)))).trans ?_⟩
  · rw [I_eq v hp]
    exact Mott.Wind.I_nonneg _ (inv_pos.mpr hp).le (mul_nonneg hv'.le hp.le) i
  simpa only [add_mul,one_mul] using hf L hl

end Sweep
