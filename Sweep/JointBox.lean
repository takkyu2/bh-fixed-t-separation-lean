module

public import Sweep.JointDense
public import Sweep.StackGain
public import Sweep.StripScale
public import Winding.LargeBox

/-! # Selecting a root in a dense macroscopic box on the full physical mesh -/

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

set_option maxHeartbeats 900000 in
theorem stack_box [NeZero (3*H)] {ζ : ℝ}
    (F : Markers H M (2*coverCost ℓ.b) ζ) (hk : F.K ≤ z)
    (hζ : 1024*ε ≤ ζ) (hle : ζ < 1)
    (hd : 2/F.b ≤ z) (hx : 2/F.x ≤ z) (hR : ThinRim ℓ ε)
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) (hw : 2048*ℓ.B ≤ H)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε) (hκ : κ+1 ≤ z)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε r) :
    LargeBox L m r w (F.b/F.K) ζ ℓ (212*u) := by
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop m,
    (tendsto_add_atTop_nat 1).eventually (step_small w (hc.insert e).time)] with n hn hm ht
  intro v P hP
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  have ht' := (hc.time_fits hκ).trans (Nat.pow_le_pow_right ℓ.base_pos hc.short_rings.height)
  let B := StripPanel.actual P le_rfl hP hp T E.lower hK hL (by omega) (by omega)
    garden hz ho hext hrows hh he hs hb
  let B' := StackPanel.actual P le_rfl hP hp T E (timing_size T ho) ht' hK hL (by omega) (by omega)
    garden hz ho hext hrows hh he hs hb
  exact joint_dense hc e F hk hζ hle hd hx hκ hw hR B B' hL ht

end Mott.Marked
