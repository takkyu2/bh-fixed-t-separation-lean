module

public import Sweep.MacroSum
public import Sweep.MacroBridge
public import Sweep.LongBalance

/-! # Macroscopic cycles with large individual winding and exactly zero total winding -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open Kernel

theorem large_balanced :
    ∃ σ G c ρ : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < ρ ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let s := 2*v/g
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          let q := c*s*L*ρ
          3*c*s ≤ macroI v g ρ i L / L ∧
          c*s ≤ macroKept v g d ρ q i L / L ∧
          c*s/(d^2 * (L:ℝ)^3) ≤ macroProb v g d ρ q i L := by
  obtain ⟨s,G,c,ρ,hs,hG,hc,hρ,h⟩ := macro_lower
  obtain ⟨s',G',_,_,_,_,he⟩ := exact_balance
  refine ⟨max s s',max G G',c/3,ρ,hs.trans (le_max_left _ _),hG.trans (le_max_left _ _),
    by positivity,hρ,?_⟩
  intro v hv g hg ht
  obtain ⟨ht,ht'⟩ := max_le_iff.mp ht
  obtain ⟨hg,hg'⟩ := max_le_iff.mp hg
  have hg₀ : 0 < g := lt_of_lt_of_le (by norm_num) (hG.trans hg)
  have hd := price_pos hv hg₀.le
  have ha : 0 < c/3 * (2*v/g) := by positivity
  filter_upwards [h v hv g hg ht,he v hv g hg' ht',eventually_gt_atTop 0,
    Mott.Wind.exponential_small (show (0:ℝ) < 1/2 by norm_num) 1 ha] with L hL hp hn hx
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hn
  have hl : 0 < (L:ℝ) := by positivity
  rw [one_mul,show -(1/2:ℝ)*L = -(L:ℝ)/2 by ring] at hx
  intro i
  dsimp only
  have hq : 0 < c/3 * (2*v/g) * L := by positivity
  have hm := (le_div_iff₀ hl).mp (hL i)
  have hk := macro_split hn hv.le hg₀.le hq.le (price v g) ρ i
  have hb : I v g i L - retained v g (price v g) i L ≤ c/3*(2*v/g)*L :=
    ((hp i).2.2.2.trans hx.le).trans (le_mul_of_one_le_right ha.le hL')
  have ha' : c/3 * (2*v/g) * L ≤
      macroKept v g (price v g) ρ (c/3*(2*v/g)*L*ρ) i L := by
    linarith only [hm,hk,hb]
  refine ⟨by rw [show 3*(c/3) = c by ring]; exact hL i,(le_div_iff₀ hl).mpr ha',?_⟩
  change _ / ((price v g)^2 * (L:ℝ)^3) ≤ macroProb v g (price v g) _ _ i L
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hl
  exact ha'.trans ((macro_prob hn hv.le hg₀.le hd.le _ _ i).trans_eq (by unfold cap; ring))

end Sweep

