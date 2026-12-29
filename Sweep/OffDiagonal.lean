module

public import Sweep.ExactVariance

/-! # The factorial second moment has asymptotically no positive excess -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


theorem small_total_error (m j : ℕ) (r β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ d R : ℕ, d ≤ R ∧ ∀ᶠ L : ℕ in atTop,
      totalError L m d R j r β (Real.exp (-(R:ℝ))) < η := by
  let C := Real.exp (β*j)^2 * allowance j r β ^ 2
  let A := fun d : ℕ => 2*Real.exp (-(d:ℝ))*compareCost m β
  have h₀ : Tendsto (fun d => C * A d) atTop (𝓝 0) := by
    simpa only [A,mul_zero,zero_mul] using
      (((radius_decay.const_mul 2).mul_const (compareCost m β)).const_mul C)
  obtain ⟨d,hd⟩ := (h₀.eventually (gt_mem_nhds hη)).exists
  let B := fun ε => C * (A d + mismatch m d j β ε)
  have hc : Continuous B := by unfold B mismatch; fun_prop
  have h₁ : Tendsto (fun R : ℕ => B (Real.exp (-(R:ℝ)))) atTop (𝓝 (C * A d)) := by
    have hh : B 0 = C * A d := by simp [B,mismatch]
    rw [← hh]
    exact (hc.continuousAt.tendsto.comp radius_decay)
  obtain ⟨R,hr,hR⟩ := ((h₁.eventually (gt_mem_nhds hd)).and (eventually_ge_atTop d)).exists
  have h₂ : Tendsto (fun L => boundaryCost L m R β) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop
      (by decide : (3:ℕ) ≠ 0))).const_div_atTop _
  have h₃ := ((h₂.const_add (mismatch m d j β (Real.exp (-(R:ℝ))))).const_add (A d)).const_mul C
  rw [add_zero] at h₃
  exact ⟨d,R,hR,h₃.eventually (gt_mem_nhds hr)⟩

theorem negligible_off (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w)
    (hb : β = ((m+1:ℕ):ℝ)*w) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop, offExact r β (k+1) L - exactShare r β (k+1) L ^ 2 < η := by
  obtain ⟨d,R,hd,he⟩ := small_total_error m (k+1) r β hη
  filter_upwards [eventually_ge_atTop (width (2*R+1)),eventually_ge_atTop (k+1+(k+1)),
    sized_tail m β (Real.exp_pos (-(R:ℝ))),he] with L hL hk hs he'
  let : NeZero L := ⟨by unfold width at hL; omega⟩
  exact (exact_variance hr ha hw hb hL hd
    (hk.trans (Nat.le_self_pow (by decide) L)) hs le_rfl).trans_lt he'

theorem strong_off {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℕ in atTop,
      offExact g⁻¹ (v*g) (k+1) L - exactShare g⁻¹ (v*g) (k+1) L ^ 2 < η := by
  have hp : 0 < g := by linarith
  have ht : 4608 ≤ v*g := le_trans (by linarith : 4608 ≤ g) (le_mul_of_one_le_left hp.le hv)
  obtain ⟨m,w,hw,hu,he⟩ := Sweep.fixed_layers ht
  exact negligible_off (inv_pos.mpr hp).le
    (Or.inr ⟨hu,(inv_anti₀ (by positivity) hg).trans Sweep.clipped_radius⟩) hw he k hη

end Mott.Tags

