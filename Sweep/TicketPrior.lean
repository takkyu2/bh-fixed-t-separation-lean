module

public import Sweep.TicketDuration
public import Sweep.PriorTail

/-! # Using fixed prior ranges to make the short-arc error arbitrarily small -/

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

variable {C₀ l : ℕ} {b₀ δ Z : ℝ}

theorem count_tiles (hl : l ≤ ℓ.d) :
    (Fintype.card (ℓ.Index l):ℝ) * (ℓ.sideAt l:ℝ)^3 = ℓ.space := by
  unfold Layout.Index
  rw [site_card,Nat.cast_pow,← mul_pow,← Nat.cast_mul,Layout.space,Layout.sideAt,Layout.sideAt,
    Nat.mul_left_comm,← pow_add,Nat.sub_add_cancel hl]

omit [NeZero L] in
theorem prior_cut (h₀ : Climb (ℓ.resize hd₀) g u₀ z₀ L₀)
    (hc : Climb (ℓ.resize hd) g u z L)
    (hz : z₀ ≤ z) : 204*u₀ ≤ (ℓ.resize hd).d :=
  (Nat.mul_le_mul_left _ (Climb.levels h₀ hc hz)).trans (hc.small_depth.trans (ℓ.resize hd).height)

set_option maxHeartbeats 1200000 in
theorem prior_fast (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (B : StackPanel (ℓ.resize hd) κ N M C S ε (Wind.price L) P.law)
    (h₀ : Climb (ℓ.resize hd₀) g u₀ z₀ L₀)
    (e₀ : ClimbExtra (ℓ.resize hd₀) 0 M z₀ (2*Catalogue.comparison) ε r)
    (hc : Climb (ℓ.resize hd) g u z L)
    (e : ClimbExtra (ℓ.resize hd) 0 M z (2*Catalogue.comparison) ε r)
    (hz : z₀ ≤ z) (hκ : κ+1 ≤ z₀) :
    rapid P (ℓ.resize hd) (204*u₀) (L^2) (1/(z₀:ℝ)) := by
  have ht := Climb.traces_small (N := N) hc e (p := 1) (k := L^2)
    (by decide) hc.pos (pow_pos (NeZero.pos L) _) (by rw [pow_one,pow_one,← pow_succ]) (hκ.trans hz)
  have ht' := ht.trans ((Climb.discounts h₀ hz 60).trans
    (small_weaken h₀.one (by decide : 2 ≤ 60)))
  have hu := Climb.prior_exposure h₀ hc hz e
  have hw := h₀.neighbors.trans (small_weaken h₀.one (by decide : 2 ≤ 31))
  have hh := rapid_estimate P B (prior_cut h₀ hc hz) (Climb.prior_rings h₀ hc hz)
    (h₀.time_fits hκ) h₀.enough_shells (pow_pos h₀.pos _) (by positivity) (h₀.cell_paid e₀) (L^2)
  have hh₀ := small_sum h₀.one (by linarith only [h₀.large] : (3:ℝ) ≤ z₀) (by decide : 1 < 2)
  have hs := one_le_pow₀ h₀.one (n := 4)
  intro i j
  refine (hh i j).trans ?_
  rw [add_right_comm (_ + _) (_ / _) (_ + _)]
  have hp : 0 ≤ 1/(z₀:ℝ)^2 := by positivity
  have hi := (le_div_iff₀ (pow_pos h₀.realpos 4)).mpr ((mul_comm _ _).le.trans hu)
  refine (add_le_add (add_le_add (hi.trans (div_le_self hp hs)) hw) ht').trans ?_
  simpa only [pow_one] using (le_trans (le_of_eq (by ring)) hh₀ :
    1/(z₀:ℝ)^2 + 1/(z₀:ℝ)^2 + 1/(z₀:ℝ)^2 ≤ 1/(z₀:ℝ)^1)

end Mott.Marked
