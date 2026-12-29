module

public import Sweep.BalanceDecay
public import Sweep.CommonWinding
public import Sweep.StationaryMass

/-! # Exact cancellation with a simultaneous minimum length per turn -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Kernel

theorem length_restriction (hv : 0 < v) (hg : 0 ≤ g) :
    let d := 2*(v*g)+6*(v * Real.exp 3)
    0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ shortI v g d i L ∧
      shortI v g d i L ≤ Real.exp (-(L:ℝ)/2) ∧
      I v g i L ≤ (d * (L:ℝ)^2)^2 + Real.exp (-(L:ℝ)/2) :=
  ⟨price_pos hv hg,always_small hv hg⟩

theorem exact_balance :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          c*(2*v/g) ≤ retained v g d i L / L ∧
          c*(2*v/g)/(d^2 * (L:ℝ)^3) ≤ balanceProb v g d i L ∧
          0 ≤ I v g i L - retained v g d i L ∧
          I v g i L - retained v g d i L ≤ Real.exp (-(L:ℝ)/2) := by
  obtain ⟨σ,G,_,c,A,hs,hG,_,hc,_,hk⟩ := common_winding
  refine ⟨σ,G,c/2,hs,hG,half_pos hc,?_⟩
  intro v hv g hg ht
  have hg' : 0 < g := lt_of_lt_of_le (by norm_num) (hG.trans hg)
  have hd := price_pos hv hg'.le
  have hl : 0 < c / 2 * (2*v/g) := by positivity
  obtain ⟨_,_,_,hx,_⟩ := hk v hv g hg ht
  filter_upwards [hx,overhead_small (price v g) A,eventually_gt_atTop 0,
    Mott.Wind.exponential_small (show (0:ℝ) < 1/2 by norm_num) 1 hl] with L hL hp hn he
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hn
  have hL₀ : 0 < (L:ℝ) := by positivity
  rw [one_mul,show -(1/2:ℝ)*L = -(L:ℝ)/2 by ring] at he
  intro i
  obtain ⟨hx,_,_,_,hu⟩ := hL.2.2 i
  obtain ⟨h₀,hb⟩ := retained_le hn hv hg'.le i
  have h := (loss_le hn hv hg'.le i hu).trans hp
  have hh : c/2*(2*v/g) ≤ retained v g (price v g) i L / L := by
    have hs := (div_le_div_of_nonneg_right h hL₀.le).trans (div_le_self
      (Real.exp_pos _).le hL')
    rw [sub_div] at hs
    linarith only [hs,he,hx]
  refine ⟨hh,?_,sub_nonneg.mpr h₀,h⟩
  change _ / ((price v g)^2 * (L:ℝ)^3) ≤ balanceProb v g (price v g) i L
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hL₀
  exact ((le_div_iff₀ hL₀).mp hh).trans (hb.trans_eq (by unfold cap; ring))

end Sweep
