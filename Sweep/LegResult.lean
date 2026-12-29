module

public import Sweep.LegAsymptotic

/-! # No ballistic cycle drift anywhere in a temperature-independent strong-coupling region -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Kernel

theorem slow_cycles :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∀ i : Axis,
        (∀ᶠ L : ℕ in atTop, c * (2*v/g) ≤ I v g i L / L) ∧
        Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^4) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^4) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := square_mass
  obtain ⟨a',b',_,_,h'⟩ := exact_pair_limit
  obtain ⟨s,G,_,c,C,_,_,_,hc,_,hw⟩ := common_winding
  obtain ⟨t,δ,u,_,hd,hz⟩ := Mott.Profile.leg_wedge
  refine ⟨max a (max a' (max s t)),max b (max b' (max G δ⁻¹)),c,ha.trans (le_max_left _ _),
    hb.trans (le_max_left _ _),hc,?_⟩
  intro v hv g hg ht i
  obtain ⟨hg,hg'⟩ := max_le_iff.mp hg
  obtain ⟨hd',hi⟩ := max_le_iff.mp hg'
  obtain ⟨hG,hi⟩ := max_le_iff.mp hi
  obtain ⟨hs,hs'⟩ := max_le_iff.mp ht
  obtain ⟨hs',hx⟩ := max_le_iff.mp hs'
  obtain ⟨hS,ht⟩ := max_le_iff.mp hx
  have hg₀ : 0 < g := by linarith
  have hv' : 1 ≤ v := by nlinarith only [hb.trans hg,(le_div_iff₀ hg₀).mp (ha.trans hs)]
  obtain ⟨_,_,_,hl,hm⟩ := h v hv g hg hs
  have he := (h' v hv g hd' hs').2.2.2.2
  obtain ⟨_,_,_,hu,hr⟩ := hw v hv g hG hS
  have hI : Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^4) atTop (𝓝 0) := by
    refine velocity_limit hv.le hg₀ i (scaled_total_limit (C := C) i ?_) ?_
    · filter_upwards [hu] with L hL using (hL.2.2 i).2.2.2
    intro d hD R hR
    obtain ⟨hd₁,hd₂,hd₃⟩ := linear_mark hD
    have ha := hz (2*v/g) ht g⁻¹ (by positivity) ((inv_le_comm₀ hg₀ hd).mpr hi)
    have hc := hm _ hd₁ ⟨1,by decide,Eventually.of_forall (fun L => by
      simp only [pow_one]; exact hd₃ L)⟩
    exact leg_limit hv' (hb.trans hg) hl he ha hd₁ hd₂ hc
      (fun _ => boundedLeg R i) (fun _ => boundedLeg_le hR i)
  refine ⟨hu.mono (fun L hL => (hL.2.2 i).1),hI,?_⟩
  have hJ := ((hr i).2.2).mul hI
  rw [mul_zero] at hJ
  refine hJ.congr' ?_
  filter_upwards [hu,eventually_gt_atTop 0] with L hL h0
  have hp : 0 < I v g i L := by
    have h := (le_div_iff₀ (by positivity : 0 < (L:ℝ))).mp (hL.2.2 i).1
    exact lt_of_lt_of_le (by positivity) h
  exact show J v g i L / I v g i L * (I v g i L / (L:ℝ)^4) = _ from by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

end Sweep
