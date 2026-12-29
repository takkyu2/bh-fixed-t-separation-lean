module

public import Sweep.FourthFit

/-! # Satisfying all requirements of the fourth moment estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512



open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096


open TestSet
variable {Q J k n t d F : ℕ} {R η κ' : ℝ}
namespace Parameters
variable (p : Parameters)

variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem usual_size (hs : p.Space e z) (hL : 768 ≤ L) :
    QuartSize L (p.traffic e z) (depth z) (depth z) (p.repair e z)
      (timeCut (p.traffic e z) (depth z)) (waveCut (p.traffic e z) z)
      (suppress (p.traffic e z) z)⁻¹ := by
  have hq := p.traffic_pos e z
  have hl := base_small hc
  exact ⟨⟨(Nat.le_self_pow (by decide : 12 ≠ 0) L).trans hc.high,
    (window_small (hs.cost.trans hl) hL).trans hc.high,hs.span.trans hl,hs.edge.trans hl,
    hq,Nat.succ_pos _,hs.time.trans hl,waveCut_pos hq z,hs.wave.trans (by exact_mod_cast hl),
    bulk_time hq z⟩,(inv_pos.mpr (suppress_pos _ z)).le,
    inv_le_one_of_one_le₀ (suppression _ _),signal_wave _ _,bulk_wave hq z⟩

theorem rare {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/1024) (hs : p.Space e z) :
    Book.RareGates Λ ε (p.intensity e z L) L (p.cutoffArc e z L) := by
  have hh : (L:ℝ)^12 ≤ (2:ℝ)^depth z := by exact_mod_cast hc.high
  have hl : 0 < L := lt_of_lt_of_le (by positivity) (base_small hc)
  refine ⟨Bound.one (by unfold Book.tileCount; positivity)
    ((tile_budget hc).trans (pow_le_pow_right₀ hc.origin (by decide))),?_,
    spray_tail (by positivity) hh (p.flagged hl (hs.divisor.trans (base_small hc)))⟩
  rw [show 2^Λ.n = depth z from hc.cap]
  exact canopy_tail (by positivity) hh he.le hu

set_option maxHeartbeats 650000 in
theorem adequate (hs : p.Space e z) (hL : 768 ≤ L) (ha : 350000 ≤ (L:ℝ)^12) :
    Adequate (p.prepared e z) L (p.traffic e z) (p.repair e z)
      (p.cutoffArc e z L) (p.intensity e z L) := by
  have hq := p.traffic_pos e z
  have hl := base_small hc
  have hl' : 0 < L := by omega
  have hd := slowdown_pos z
  have hc' : (L:ℝ)^12 ≤ (2:ℝ)^depth z := by exact_mod_cast hc.high
  have hi := p.intensity_pos e z hl'
  have hm := (p.intensity_ge e z hl').trans
    (pow_le_pow_right₀ hc.origin (by decide : 3 ≤ 12))
  refine ⟨p.usual_size hc hs hL,pack_bounds hq (p.intensity_mul e z hl'),
    inv_pos.mpr (suppress_pos _ _),hi,p.intensity_le hl' (hs.pins.trans hl),
    Nat.one_le_pow _ _ hc.pos,?_,p.arc_fraction e z L,
    div_nonneg (inv_pos.mpr hd).le zero_le_two,inv_pos.mpr hd,drain_wave hq z,delay z,
    ha,?_,hm,?_⟩
  · exact (div_le_iff₀ hi).mp (hm.trans hc')
  · have ht : (p.traffic e z:ℝ) ≤ L := by exact_mod_cast hs.cost.trans hl
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hc.origin (by decide)
  · apply Bound.zero (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      (by simpa using (peak_tail (by positivity) hc').2)
    change -(threshold z:ℝ)/4 ≤ -(threshold z:ℝ)/20
    linarith [Nat.cast_nonneg (α := ℝ) (threshold z)]

end Parameters

end Mott.Wind.Scale
