module

public import Sweep.ShortMesh
public import Sweep.Charge
public import Sweep.Limits

/-! # A volume-independent right cutoff for the exchange-positive sets -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


def D : ℝ := G^2 / 512
def C : ℝ := 4 * Mott.Catalogue.comparison * Real.exp 1

theorem C_pos : 0 < C := mul_pos (mul_pos (by norm_num) Mott.Catalogue.comparison_pos)
  (Real.exp_pos _)
theorem D_pos : 0 < D := div_pos (pow_pos G_pos _) (by norm_num)

theorem far_ge (hv : 512 ≤ v) (hg : D * v ≤ g) : G ≤ g := by
  have hh := G_one
  refine le_trans ?_ hg
  rw [D,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 512)]
  exact mul_le_mul (by nlinarith) hv (by norm_num) (sq_nonneg _)

theorem tail_exp (hv : 512 ≤ v) (hg : D * v ≤ g) (hL : 3 ≤ L) (k : ℕ) :
    tail v g k L ≤ C * Real.exp (-(k:ℝ)/4) := by
  have hG := far_ge hv hg
  have hp := G_pos.trans_le hG
  have hr : g⁻¹ ≤ Mott.strength := by
    simpa only [G,Mott.strength,inv_inv] using inv_anti₀ G_pos hG
  have hb : 512 ≤ v*g := hv.trans (le_mul_of_one_le_right (by linarith) (G_one.trans hG))
  have ht : v*g*(g⁻¹)^2 ≤ 512*Mott.strength^2 := by
    have he : Mott.strength = G⁻¹ := by rw [G,inv_inv]; rfl
    rw [he]
    have := G_pos
    unfold D at hg
    field_simp
    linarith
  rw [tail_eq v hp]
  refine (Mott.Short.tail_bound hL (inv_pos.mpr hp).le hr hb ht k).trans_eq ?_
  unfold Mott.Short.limitBound Mott.Short.prefactor C
  calc
    _ = 4 * Mott.Catalogue.comparison *
        (Real.exp (1/2 - (k:ℝ)/4) * Real.exp (1/2)) := by ring
    _ = _ := by
      rw [← Real.exp_add, mul_assoc (4 * Mott.Catalogue.comparison),← Real.exp_add]
      ring_nf

theorem vanish_of_exp (hv : 0 ≤ v) (hg : 0 ≤ g) {A c : ℝ} (hc : 0 < c)
    (h : ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, tail v g k L ≤ A * Real.exp (-c * k)) :
    θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) := by
  have he : Tendsto (fun k : ℕ => c * (k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have ht : Tendsto (fun k : ℕ => A * Real.exp (-c * k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp he).const_mul A
  have hu : θplus v g ≤ 0 := le_of_tendsto_of_tendsto (θplus_limit hv hg) ht
    (Eventually.of_forall fun k =>
      limsup_le_of_le (tail_lower hv hg k).isCoboundedUnder_le (h k))
  have hl : 0 ≤ θminus v g := le_ciInf (tail_limit_nonneg hv hg)
  have h₁ := hu.antisymm (hl.trans (θ_order hv hg))
  exact ⟨h₁,((θ_order hv hg).trans hu).antisymm hl,zero_from_θ hv hg h₁⟩

theorem far_vanish (hv : 512 ≤ v) (hg : D * v ≤ g) :
    θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
    ∀ i, Tendsto (Y v g i) atTop (𝓝 0) := by
  have hG := far_ge hv hg
  have hp := G_pos.trans_le hG
  have h : ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, tail v g k L ≤ C * Real.exp (-(1/4) * k) := by
    intro k
    filter_upwards [eventually_ge_atTop 3] with L hl
    convert tail_exp hv hg hl k using 3
    ring
  obtain ⟨h₁,h₂,h₃⟩ := vanish_of_exp (by linarith) hp.le (by norm_num) h
  exact ⟨h₁,h₂,h₃, charge_limit hv hG⟩

theorem far_upper (hv : 512 ≤ v) : D*v ∈ upperBounds (infiniteCycles v) := by
  intro g hg
  by_contra! he
  exact (ne_of_gt hg.2) (far_vanish hv he.le).1

end Sweep
