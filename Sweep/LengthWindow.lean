module

public import Sweep.LengthLog

/-! # The intensity of actual cycles in macroscopic length intervals -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

theorem probe_pos (hv : 0 ≤ v) (hg : 0 ≤ g) (ha : 0 < a) (L : ℕ) :
    0 ≤ probe v g (readout a) L := by
  apply sum_nonneg
  intro σ _
  refine mul_nonneg (law_nonneg hv hg _) (sum_nonneg fun C _ =>
    mul_nonneg (part_unit C).1 ?_)
  rw [readout]
  split
  next h => exact inv_nonneg.mpr (ha.trans h).le
  exact le_rfl

theorem log_limit (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : θminus v g ∈ Set.Icc (0:ℝ) 1)
    (hs : SuccessorLaw v g) (ha : 0 < a) (hb : a ≤ θminus v g) :
    Tendsto (probe v g (readout a)) atTop (𝓝 (Real.log (θminus v g) - Real.log a)) := by
  let θ := θminus v g
  have hc : ContinuousAt (fun b => Real.log θ - Real.log b) a :=
    continuousAt_const.sub (Real.continuousAt_log ha.ne')
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · rcases hb.eq_or_lt with he|he
    · rw [he,sub_self] at hx
      exact Eventually.of_forall fun L => hx.trans_le (probe_pos hv hg ha L)
    have hh := (hc.continuousWithinAt (s := Set.Ioi a)).tendsto.eventually (lt_mem_nhds hx)
    have hl : ∀ᶠ b in 𝓝[>] a, b < θ := (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds
    obtain ⟨b,hb',hb₁,hb₂⟩ := (hh.and (hl.and self_mem_nhdsWithin)).exists
    have hm := weak hv hg ht hs (smooth_cont ha b)
    have hu := (log_bounds ha hb₂ hb₁.le).1
    filter_upwards [hm.eventually (lt_mem_nhds (hb'.trans_le hu))] with L hL
    exact hL.trans_le (probe_mono hv hg (fun y _ => (smooth_between ha hb₂ y).2) L)
  have hh := (hc.continuousWithinAt (s := Set.Iio a)).tendsto.eventually (gt_mem_nhds hx)
  have hl : ∀ᶠ b in 𝓝[<] a, 0 < b := (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb',hb₁,hb₂⟩ := (hh.and (hl.and self_mem_nhdsWithin)).exists
  have hm := weak hv hg ht hs (smooth_cont hb₁ a)
  have hu := (log_bounds hb₁ hb₂ hb).2
  filter_upwards [hm.eventually (gt_mem_nhds (hu.trans_lt hb'))] with L hL
  exact (probe_mono hv hg (fun y _ => (smooth_between hb₁ hb₂ y).1) L).trans_lt hL

def number (a b : ℝ) (σ : Perm L) :=
  ∑ C ∈ cycles σ, if part C ∈ Set.Ioc a b then (1:ℝ) else 0

theorem count_eq (ha : 0 < a) (hab : a ≤ b) (σ : Perm L) :
    number a b σ = evaluate σ (readout a) - evaluate σ (readout b) := by
  rw [number,evaluate,evaluate,← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  simp only [readout,Set.mem_Ioc]
  by_cases hx : b < part C
  · simp [hx,hab.trans_lt hx,not_le.mpr hx]
  rw [ite_eq_right hx]
  split
  next h => rw [ite_eq_left h.1,mul_inv_cancel₀ (ha.trans h.1).ne',mul_zero,sub_zero]
  next h => rw [ite_eq_right (fun hx' => h ⟨hx',le_of_not_gt hx⟩),sub_self]

theorem window (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : θminus v g ∈ Set.Icc (0:ℝ) 1)
    (hs : SuccessorLaw v g) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ θminus v g) :
    Tendsto (fun L => avg v g (fun σ : Perm L => number a b σ)) atTop (𝓝 (Real.log (b/a))) := by
  have h := (log_limit hv hg ht hs ha (hab.trans hb)).sub
    (log_limit hv hg ht hs (ha.trans_le hab) hb)
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne']
  simp only [count_eq ha hab,avg_sub] 
  rw [show Real.log b - Real.log a = (Real.log (θminus v g) - Real.log a) -
    (Real.log (θminus v g) - Real.log b) by ring]
  exact h

end Length

end Sweep
