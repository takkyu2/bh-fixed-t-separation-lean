module

public import Sweep.PhaseDensity
public import Sweep.ExactEdges
public import Sweep.DuoWinding

/-! # A common set of constants for isothermal separation, winding and the length ratio -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open MeasureTheory

set_option maxHeartbeats 1000000 in
theorem single_sweep :
    ∃ σ G v₀ c A b : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < c ∧ 0 < A ∧ 0 < b ∧
      (∀ v, MeasurableSet (exchangePhase v c) ∧ ∀ i, exchangePhase v c ⊆ normal v i) ∧
      Tendsto (fun v => volume.real (exchangePhase v c ∩ Set.Icc 0 (2*v/σ)) / (2*v/σ))
        atTop (𝓝 1) ∧
      (∀ i, Tendsto (fun v => volume.real (normal v i ∩ Set.Icc 0 (2*v/σ)) / (2*v/σ))
        atTop (𝓝 1)) ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧ G < 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧
          2*v/σ ≤ sSup (positiveLimit (P₂ v)) ∧
          sSup (positiveLimit (P₂ v)) ≤ sSup (macroscopic v) ∧
          sSup (macroscopic v) ≤ sSup (ordinaryCycles v) ∧
          sSup (ordinaryCycles v) = sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (positiveLimit (P₂ v)) ∧
            t * sSup (sf v i) < t * sSup (macroscopic v)) ∧
        (∀ g ∈ Set.Icc (2^18/v) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G, ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        Set.Icc G (2*v/σ) ⊆ exchangePhase v c ∧
        1 - G/(2*v/σ) ≤ volume.real (exchangePhase v c ∩ Set.Icc 0 (2*v/σ)) / (2*v/σ) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          ∀ L : ℕ, 3 ≤ L → ∀ k, tail v g k L ≤ A * Real.exp (-b*k) := by
  obtain ⟨s,B,u,_,_,A,b,_,hs,hB,hu,_,_,hA,hb,_,h⟩ := strong_separation
  obtain ⟨r,D,c,_,hr,hD,hc,_,hκ⟩ := intensity_result
  let σ := max s r
  let F := max B D
  let U := max u (σ*F)
  have hs' : 2048 ≤ σ := hs.trans (le_max_left _ _)
  have hF' : 10^19 ≤ F := hB.trans (le_max_left _ _)
  have hU' : 2^45 ≤ U := hu.trans (le_max_left _ _)
  have hσ : 0 < σ := by linarith only [hs']
  have hF : 0 < F := by linarith only [hF']
  have hU : 0 < U := by linarith only [hU']
  have wedge (v : ℝ) (hv : U ≤ v) :
      2*F ≤ 2*v/σ ∧ Set.Icc F (2*v/σ) ⊆ exchangePhase v c := by
    obtain ⟨hu',he⟩ := max_le_iff.mp hv
    have hv' := hU.trans_le hv
    refine ⟨(le_div_iff₀ hσ).mpr (by linarith only [he]),?_⟩
    intro g hg
    have hg' := hF.trans_le hg.1
    obtain ⟨hg₀,hg₁⟩ := max_le_iff.mp hg.1
    have hgs : σ ≤ 2*v/g := (le_div_iff₀ hg').mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hσ).mp hg.2)
    obtain ⟨hgs₀,hgs₁⟩ := max_le_iff.mp hgs
    have hgv : g ≤ 2*v/s := (le_div_iff₀ (by linarith only [hs] : 0 < s)).mpr
      (by rw [mul_comm]; exact (le_div_iff₀ hg').mp hgs₀)
    obtain ⟨_,_,_,hf,hm,_⟩ := h v hu'
    obtain ⟨ht,hθ,h₁,hp,_⟩ := hm g ⟨hg₀,hgv⟩
    obtain ⟨d,hd,hd',_,_,hl⟩ := hκ v hv' g hg₁ hgs₁
    exact ⟨hg',_,d,ht,hθ.trans_lt h₁,hd,hd',(hf g hg₀).1,hp,fun i =>
      ⟨(hl i).2.2.2,(hl i).1,(hl i).2.1,(hl i).2.2.1⟩⟩
  have incl (v : ℝ) (hv : U ≤ v) : F ≤ 2*v/σ ∧ Set.Icc F (2*v/σ) ⊆ exchangePhase v c :=
    ⟨(by linarith only [hF] : F ≤ 2*F).trans (wedge v hv).1,(wedge v hv).2⟩
  refine ⟨σ,F,U,c,A,b,hs',hF',hU',hc,hA,hb,fun v =>
    ⟨Phase.measurable_phase v c,phase_normal v c⟩,Phase.density hσ hF hU _ incl,?_,?_⟩
  · intro i
    exact Phase.density hσ hF hU _ (fun v hv =>
      ⟨(incl v hv).1,(incl v hv).2.trans (phase_normal v c i)⟩)
  intro v hv
  have hv' := hU.trans_le hv
  obtain ⟨he,hm⟩ := wedge v hv
  obtain ⟨_,hi,hw,hf,_,ht⟩ := h v ((le_max_left _ _).trans hv)
  refine ⟨he,lt_of_lt_of_le (by linarith only [hF]) he,?_,hw,
    fun g hg => (hf g ((le_max_left _ _).trans hg)).2.2,hm,
    (Phase.sandwich hσ hF hv' (incl v hv).1 _ hm).1,?_⟩
  · intro i
    obtain ⟨h₁,_,_,h₂,_,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hi i
    have hq : 2*v/σ ≤ 2*v/s :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [hs]) (le_max_left _ _)
    exact ⟨h₁,h₂,hq.trans h₃,h₄,h₅,h₆,h₇,fun t ht' =>
      ⟨h₈ t ht',(h₈ t ht').trans_le (mul_le_mul_of_nonneg_left h₄ ht'.le)⟩⟩
  · intro g hg
    obtain ⟨hl,hj,hp,hy,hh,_⟩ := ht g hg
    exact ⟨hl,hj,hp,hy,fun _ hL => (hh _ hL).1⟩

end Sweep
