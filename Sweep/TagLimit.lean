module

public import Sweep.TagScales

/-! # Thermodynamic limit of every fixed canonical cycle share -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

theorem exact_limit (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w)
    (hb : β = ((m+1:ℕ):ℝ)*w) (k : ℕ) :
    ∃ q : ℝ, Tendsto (exactShare r β (k+1)) atTop (𝓝 q) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro η hη
  obtain ⟨d,R,ε,hε,hd,he,hc,hb'⟩ := choose_radii m (k+1) r β hη
  have ha' : ∀ᶠ L in atTop, width R ≤ L ∧ k+1 ≤ L^3 ∧ sized L m β ε := by
    filter_upwards [eventually_ge_atTop (width R),eventually_ge_atTop (k+1),sized_tail m β hε]
      with L hl hk hs
    exact ⟨hl,hk.trans (Nat.le_self_pow (by norm_num) _),hs⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha'
  refine ⟨N,fun L hl P hp => ?_⟩
  obtain ⟨hL,hk,hs⟩ := hN L hl
  obtain ⟨hP,hk',hs'⟩ := hN P hp
  let : NeZero L := ⟨by unfold width at hL; omega⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (exact_gap hr ha hw hb hL hP hd hk hk' hs hs' he hc) hb'

theorem strong_limit {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ) :
    ∃ q : ℝ, Tendsto (exactShare g⁻¹ (v*g) (k+1)) atTop (𝓝 q) := by
  have hp : 0 < g := by linarith
  have ht : 4608 ≤ v*g := le_trans (by linarith : 4608 ≤ g) (le_mul_of_one_le_left hp.le hv)
  obtain ⟨m,w,hw,hu,he⟩ := Sweep.fixed_layers ht
  exact exact_limit (inv_pos.mpr hp).le
    (Or.inr ⟨hu,(inv_anti₀ (by positivity) hg).trans Sweep.clipped_radius⟩) hw he k

end Mott.Tags

