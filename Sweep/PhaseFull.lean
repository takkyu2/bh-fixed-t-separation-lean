module

public import Sweep.Isothermal
public import Sweep.CoreMass
public import Sweep.PhaseHigh

/-! # Full density with an arbitrarily small deficit of particles on long cycles -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open MeasureTheory

theorem full_result :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∃ (σ G : ℝ) (A : ℕ),
      2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < A ∧
      (∀ᶠ L : ℕ in atTop, ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        1-η ≤ tail v g (L^3/(A*(Nat.log 2 L+1))) L) ∧
      (∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        g ∈ exchangePhase v c ∧ 1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g) ∧
      (∀ v ≥ (0:ℝ), MeasurableSet {g ∈ exchangePhase v c |
        1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g}) ∧
      Tendsto (fun v => volume.real ({g ∈ exchangePhase v c |
        1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g} ∩ Set.Icc 0 (2*v/σ)) / (2*v/σ))
          atTop (𝓝 1) := by
  obtain ⟨s,D,u,c,_,_,hs,hD,hu,hc,_,_,_,_,_,h⟩ := single_sweep
  refine ⟨c,hc,?_⟩
  intro η hη
  obtain ⟨r,F,A,hr,hF,hA,ht,hm⟩ := high_tail hη
  let S := max r (max s u)
  let B := max F D
  have hB : 10^19 ≤ B := hF.trans (le_max_left _ _)
  have hS : 2048 ≤ S := hr.trans (le_max_left _ _)
  have hB' : 0 < B := by linarith only [hB]
  have hS' : 0 < S := by linarith only [hS]
  have he (v : ℝ) (hv : 0 < v) (g : ℝ) (hg : B ≤ g) (hx : S ≤ 2*v/g) :
      g ∈ exchangePhase v c ∧ 1-η ≤ θminus v g ∧ 1/2-η ≤ Pminus v g := by
    have hg' := hB'.trans_le hg
    obtain ⟨hg₁,hg₂⟩ := max_le_iff.mp hg
    obtain ⟨hx₁,hx'⟩ := max_le_iff.mp hx
    obtain ⟨hx₂,hx₃⟩ := max_le_iff.mp hx'
    have hv' : u ≤ v := by
      have h₁ := (le_div_iff₀ hg').mp hx₃
      nlinarith only [h₁,hD,hg₂,hu]
    have hgv : g ≤ 2*v/s := (le_div_iff₀ (by linarith only [hs] : 0 < s)).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hg').mp hx₂)
    obtain ⟨_,_,_,_,_,hp,_⟩ := h v hv'
    have hj := hp (show g ∈ Set.Icc D (2*v/s) from ⟨hg₂,hgv⟩)
    have hf := hm v hv g hg₁ hx₁
    exact ⟨hj,hf,Phase.close_to_full hv.le hj hf⟩
  refine ⟨S,B,A,hS,hB,hA,?_,he,fun _ hv => Phase.measurable_high hv _ _,?_⟩
  · filter_upwards [ht] with L hL
    exact fun v hv g hg hx => hL v hv g (le_trans (le_max_left _ _) hg)
      (le_trans (le_max_left _ _) hx)
  refine Phase.density hS' hB' (mul_pos hS' hB') _ ?_
  intro v hv
  have hv' := (mul_pos hS' hB').trans_le hv
  refine ⟨(le_div_iff₀ hS').mpr (by linarith only [hv,hv']),?_⟩
  intro g hg
  exact he v hv' g hg.1 ((le_div_iff₀ (hB'.trans_le hg.1)).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hS').mp hg.2))

end Sweep
