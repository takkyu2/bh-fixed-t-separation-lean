module

public import Sweep.MacroModel
public import Sweep.FullDeck
public import Sweep.Bridge

/-! # Returning the uniform long-cycle lower bound to the canonical word law -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open Mott.Wind.Recorder

theorem macro_eq (v ρ : ℝ) (hg : 0 < g) (i : Axis) (L : ℕ) :
    macroI v g ρ i L = exactMean squares (sizeCut (L^3) ρ) L g⁻¹ (v*g) i := by
  unfold macroI exactMean Mott.Wind.block
  simp_rw [mass_eq v hg]
  refine tsum_congr fun n => sum_congr rfl fun h _ => congrArg (Mott.mass g⁻¹ (v*g) h * ·) ?_
  unfold macroPart observe
  refine sum_congr rfl fun A _ => ?_
  change _ = sizeCut (L^3) ρ A.card * (WC h.2.2 i A:ℝ)^2
  simp [selected,sizeCut,sq_nonneg]

theorem macro_lower :
    ∃ σ G c ρ : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < ρ ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        ∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ macroI v g ρ i L / L := by
  obtain ⟨s,δ,c,ρ,hs,hδ,hc,hρ,h⟩ := Mott.Wind.ScaleChoice.macro_lower
  refine ⟨s,max (10^19) δ⁻¹,c,ρ,hs,le_max_left _ _,hc,hρ,?_⟩
  intro v _ g hg ht
  obtain ⟨hg,hd⟩ := max_le_iff.mp hg
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hi : g⁻¹ ≤ δ := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hd
  filter_upwards [h _ ht _ (inv_pos.mpr hg') hi] with L hL
  intro i
  rw [macro_eq _ _ hg',← exchange_time v hg']
  exact hL i

end Sweep

