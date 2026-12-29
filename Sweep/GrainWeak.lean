module

public import Sweep.GrainDensity

/-! # Continuous length tests for the physical squared winding -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


theorem limit_error (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ κ) (hc : Continuous φ)
    (hd : Continuous ψ) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x - ψ x| ≤ ε) :
    |limit t κ φ - limit t κ ψ| ≤ 2*κ*ε := by
  rw [limit,limit,← mul_sub,← intervalIntegral.integral_sub
    ((cont t hc).intervalIntegrable ..) ((cont t hd).intervalIntegrable ..),
    abs_mul,abs_of_nonneg (mul_nonneg zero_le_two hk)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · rw [Set.uIoc_of_le zero_le_one]
    intro x hx
    have ha := hx.1.le
    rw [Real.norm_eq_abs,shape,shape,← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha)).trans
      (h _ ⟨mul_nonneg ht.1 ha,(mul_le_of_le_one_right ht.1 hx.2).trans ht.2⟩)
  simp

theorem weak (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : 0 ≤ κ)
    (hi : Tendsto (fun L : ℕ => I v g i L/L) atTop (𝓝 κ))
    (h : ∀ e, Tendsto (fun L : ℕ => moment v g e i L/L) atTop (𝓝 (amplitude t e * κ)))
    (hc : Continuous φ) :
    Tendsto (fun L : ℕ => test v g φ i L/L) atTop (𝓝 (limit t κ φ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/(3*κ+2)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : δ*(3*κ+2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hc.continuousOn δ hd
  have hb (x) (hx : x ∈ Set.Icc (0:ℝ) 1) := (hp x hx).le
  filter_upwards [Metric.tendsto_nhds.mp (poly hv hg h p) δ hd,
    hi.eventually (ge_mem_nhds (show κ < κ+1 by linarith))] with L hL hl
  have hp' : Continuous (fun x => p.eval x) := p.continuous
  have ha := div_le_div_of_nonneg_right (close hv hg hp' hc hb i L) (Nat.cast_nonneg (α:=ℝ) L)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L),← abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L),
    sub_div,mul_div_assoc,abs_le] at ha
  have hm := mul_le_mul_of_nonneg_left (Set.mem_Iic.mp hl) hd.le
  have hz := abs_le.mp (limit_error ht hk hp' hc hb)
  rw [Real.dist_eq,abs_lt] at hL ⊢
  constructor <;> linarith only [ha,hz,hL,heq,hm]

end Sweep.Grains
