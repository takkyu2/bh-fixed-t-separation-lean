module

public import Sweep.WideCompact
public import Sweep.WideLoss

/-! # Positive probability of macroscopic winding with exact cancellation on compact exchange intervals -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open Kernel

theorem uniform_chance :
    ∃ S : ℝ, 2048 ≤ S ∧ ∀ B ≥ S, ∃ v₀ ρ c p : ℝ,
      2^45 ≤ v₀ ∧ 0 < ρ ∧ 0 < c ∧ 0 < p ∧
      (∀ v ≥ v₀, 10^19 ≤ 2*v/B) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ i, p ≤ macroProb v g d ρ (c*(2*v/g)*L) i L := by
  obtain ⟨S,hS,h⟩ := Mott.Wind.ScaleChoice.wide_compact
  refine ⟨S,hS,fun B hB => ?_⟩
  obtain ⟨R,ρ,a,p,hR,hρ,ha,hp,he⟩ := h B hB
  have hb : 0 < B := lt_of_lt_of_le (by norm_num) (hS.trans hB)
  refine ⟨max (2^45) (B * max (max G (10^19)) R⁻¹),ρ,a/B,p/2,
    le_max_left _ _,hρ,div_pos ha hb,half_pos hp,?_,?_⟩
  · intro v hv
    have hx : B * 10^19 ≤ v := (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans (le_max_left _ _)) hb.le).trans ((le_max_right _ _).trans hv)
    rw [le_div_iff₀ hb]
    linarith only [hx,hb]
  filter_upwards [he,interval_probability hS hB ha hp ρ] with L he hl
  intro v hv g hg
  obtain ⟨hv₁,hv₂⟩ := max_le_iff.mp hv
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv₁
  have hx : B * max G R⁻¹ ≤ v := le_trans
    (mul_le_mul_of_nonneg_left (max_le_max (le_max_left _ _) le_rfl) hb.le) hv₂
  obtain ⟨hg₁,hg',hr,ht⟩ := inside hS hB hR hx hg
  rw [← one_div] at hr
  exact fun i => hl v hv' g (by linarith only [hg₁,G_pos]) ht i (he g v hg' hv' ht hr i)

end Sweep

