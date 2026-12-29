module

public import Sweep.LengthCut

/-! # Arbitrary diverging particle cutoffs, including the mesoscopic boundary -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

def ratio (k L : ℕ) := (k:ℝ) / ((L^3:ℕ):ℝ)

theorem diagonal_upper (hv : 0 ≤ v) (hg : 0 ≤ g) (he : θminus v g = θplus v g)
    {k N : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hN : Tendsto N atTop atTop)
    (hx : θminus v g < x) :
    ∀ᶠ j in atTop, tail v g (k j) (N j) < x := by
  rw [he] at hx
  obtain ⟨a,ha⟩ := ((θplus_limit hv hg).eventually (gt_mem_nhds hx)).exists
  filter_upwards [hk.eventually (eventually_ge_atTop a),
    hN.eventually (eventually_lt_of_limsup_lt ha (tail_upper hv hg a))] with i hi ht
  exact (tail_anti hv hg _ hi).trans_lt ht

theorem moving (hv : 0 ≤ v) (hg : 0 ≤ g) (ht : θminus v g ∈ Set.Icc (0:ℝ) 1)
    (he : θminus v g = θplus v g) (hs : SuccessorLaw v g)
    {k N : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hN : Tendsto N atTop atTop)
    (ha : 0 ≤ a) (h : Tendsto (fun j => ratio (k j) (N j)) atTop (𝓝 a)) :
    Tendsto (fun j => tail v g (k j) (N j)) atTop (𝓝 (max (θminus v g - a) 0)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · by_cases h0 : x < 0
    · exact Eventually.of_forall fun j => h0.trans_le (tail_unit hv hg _ _).1
    have h1 := (lt_max_iff.mp hx).resolve_right h0
    obtain ⟨c,hc,hc'⟩ := exists_between (show a < θminus v g - x by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_between hc
    have hh : x < target (θminus v g) (ramp b c) :=
      (show x < θminus v g - c by linarith).trans_le
        (ramp_lower (ha.trans hb.le) hb' (by linarith))
    have hm := weak hv hg ht hs (ramp_cont b c)
    filter_upwards [h.eventually (gt_mem_nhds hb),hN.eventually (eventually_gt_atTop 0),
      hN.eventually (hm.eventually (lt_mem_nhds hh))] with j hj hj' hz
    have : NeZero (N j) := ⟨hj'.ne'⟩
    exact hz.trans_le ((lower hv hg hb' hj.le _).trans_eq (cut_eq ..))
  obtain ⟨hx,h0⟩ := max_lt_iff.mp hx
  by_cases h1 : θminus v g < x
  · exact diagonal_upper hv hg he hk hN h1
  obtain ⟨b,hb,hb'⟩ := exists_between (show θminus v g - x < a by linarith)
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  have hh : target (θminus v g) (ramp b c) < x :=
    (ramp_upper (by linarith) hc ht.1).trans_lt (max_lt (by linarith) h0)
  have hm := weak hv hg ht hs (ramp_cont b c)
  filter_upwards [h.eventually (lt_mem_nhds hc'),hN.eventually (eventually_gt_atTop 0),
    hN.eventually (hm.eventually (gt_mem_nhds hh))] with j hj hj' hz
  have : NeZero (N j) := ⟨hj'.ne'⟩
  exact lt_of_le_of_lt ((cut_eq ..).symm.trans_le (upper hv hg hc hj.le _)) hz

end Length

end Sweep
