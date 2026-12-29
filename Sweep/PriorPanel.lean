module

public import Sweep.PriorExpense

/-! # Uniform comparison across meshes and subextensive powers -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512



open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096


variable {z₀ u₀ L₀ p k m₀ m₁ : ℕ} {hd : 210*g*u ≤ m₁} {hd₀ : 210*g*u₀ ≤ m₀}

set_option maxHeartbeats 1200000 in
theorem prior_panel (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (B : StackPanel (ℓ.resize hd) κ N M C S ε (Wind.price L) P.law)
    (h₀ : Climb (ℓ.resize hd₀) g u₀ z₀ L₀)
    (e₀ : ClimbExtra (ℓ.resize hd₀) 0 M z₀ (2*Catalogue.comparison) ε r)
    (hc : Climb (ℓ.resize hd) g u z L)
    (e : ClimbExtra (ℓ.resize hd) 0 M z (2*Catalogue.comparison) ε r)
    (hz : z₀ ≤ z) (hκ : κ+1 ≤ z₀)
    (hp : 0 < p) (hp' : p ≤ z) (hk : 0 < k) (hk' : k^p*L ≤ (L^3)^p) :
    traceMass (slice (L^3) h (cubicRates L r) t ^ J) (z₀^600) /
        symTrace (slice (L^3) h (cubicRates L r) t ^ J) -
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) k /
        symTrace (slice (L^3) h (cubicRates L r) t ^ J) ≤ 1/(z₀:ℝ) := by
  have ht := Climb.traces_small (N := N) hc e hp hp' hk hk' (hκ.trans hz)
  have ht' := ht.trans ((Climb.discounts h₀ hz 60).trans
    (small_weaken h₀.one (by decide : 2 ≤ 60)))
  have hu := Climb.prior_exposure h₀ hc hz e
  have hv := Climb.prior_load h₀
  have hδ : 0 ≤ 1/(z₀:ℝ)^36 := by positivity
  have hB := pow_pos h₀.realpos 4
  have hA := pow_pos h₀.pos 600
  have hh := middle_trace P B hc.mass (Climb.prior_rings h₀ hc hz)
    (h₀.time_fits hκ) h₀.enough_shells (pow_pos h₀.pos _) hδ (h₀.cell_paid e₀) hA hB k
  refine (hh.trans (add_le_add (add_le_add hu ht') hv)).trans ?_
  simpa only [pow_one] using
    (show 1/(z₀:ℝ)^2 + 1/(z₀:ℝ)^2 + 1/(z₀:ℝ)^2 ≤ 1/(z₀:ℝ)^1 by
      refine le_trans ?_ (small_sum h₀.one (by linarith only [h₀.large] : (3:ℝ) ≤ z₀)
        (by decide : 1 < 2))
      exact le_of_eq (by ring))

end Mott.Marked

