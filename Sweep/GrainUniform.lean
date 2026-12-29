module

public import Sweep.GrainCut

/-! # Uniform winding profile all the way down to zero relative length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


open Length (ramp ramp_cont)

variable (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : 0 < t) (hk : 0 ≤ κ)
    (hi : Tendsto (fun L : ℕ => I v g i L/L) atTop (𝓝 κ))
    (h : ∀ φ, Continuous φ → Tendsto (fun L : ℕ => test v g φ i L/L) atTop (𝓝 (limit t κ φ)))
include hv hg ht hk hi h

theorem moving {r : ℕ → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ha : 0 ≤ ρ) (hr : Tendsto r atTop (𝓝 ρ)) :
    Tendsto (fun j => macroI v g (r j) i (N j)/(N j:ℝ)) atTop (𝓝 (profile t κ ρ)) := by
  have hc : Tendsto (profile t κ) (𝓝 ρ) (𝓝 (profile t κ ρ)) :=
    (profile_cont t κ).continuousAt
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · have hh : ∀ᶠ u in 𝓝[>] ρ, ρ < u := self_mem_nhdsWithin
    obtain ⟨b,hb,hb'⟩ := (hh.and ((hc.eventually (lt_mem_nhds hx)).filter_mono
      nhdsWithin_le_nhds)).exists
    obtain ⟨a,h₁,h₂⟩ := exists_between hb
    have he := lt_of_lt_of_le (Set.mem_Ioi.mp hb') (ramp_low ht hk (ha.trans h₁.le) h₂)
    filter_upwards [hr.eventually (gt_mem_nhds h₁),hN.eventually (eventually_gt_atTop 0),
      hN.eventually ((h _ (ramp_cont a b)).eventually (lt_mem_nhds he))] with j hj hL hy
    exact lt_of_lt_of_le (Set.mem_Ioi.mp hy)
      (div_le_div_of_nonneg_right (lower hv hg hL h₂ (Set.mem_Iio.mp hj).le i) (by positivity))
  rcases ha.eq_or_lt with hh|hh
  · subst ρ
    rw [profile_zero] at hx
    filter_upwards [hN.eventually (hi.eventually (gt_mem_nhds hx))] with j hj
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (start hv hg i _) (by positivity))
      (Set.mem_Iio.mp hj)
  have hu : ∀ᶠ u in 𝓝[<] ρ, u < ρ := self_mem_nhdsWithin
  obtain ⟨a,ha',ha'',hx'⟩ := (hu.and (((eventually_gt_nhds hh).and
    (hc.eventually (gt_mem_nhds hx))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨b,h₁,h₂⟩ := exists_between ha'
  have he := (ramp_high ht hk ha''.le h₁).trans_lt (Set.mem_Iio.mp hx')
  filter_upwards [hr.eventually (lt_mem_nhds h₂),hN.eventually (eventually_gt_atTop 0),
    hN.eventually ((h _ (ramp_cont a b)).eventually (gt_mem_nhds he))] with j hj hL hy
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_right (upper hv hg hL h₁ (Set.mem_Ioi.mp hj).le i) (by positivity))
    (Set.mem_Iio.mp hy)

theorem uniform (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ ρ ∈ Set.Icc (0:ℝ) 1,
      |macroI v g ρ i L/L - profile t κ ρ| < ε := by
  rw [eventually_atTop]
  by_contra! hn
  choose N hN r hr he using hn
  obtain ⟨a,ha,f,hf,ht'⟩ := isCompact_Icc.tendsto_subseq hr
  have hN' := (tendsto_atTop_mono hN tendsto_id).comp hf.tendsto_atTop
  have hu := moving hv hg ht hk hi h hN' ha.1 ht'
  have hx := (hu.sub ((profile_cont t κ).continuousAt.tendsto.comp ht')).abs
  rw [sub_self,abs_zero] at hx
  obtain ⟨j,hj⟩ := (hx.eventually (gt_mem_nhds hε)).exists
  exact not_lt_of_ge (he (f j)) (Set.mem_Iio.mp hj)

end Sweep.Grains
