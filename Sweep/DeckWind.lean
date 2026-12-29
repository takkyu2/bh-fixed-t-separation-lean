module

public import Sweep.DeckLimit
public import Sweep.FullPair

/-! # Long-cycle winding at a fixed physical volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Wind

variable {L m H M N C S g u z R b d k₀ j V Q κ l₀ m₀ t₀ : ℕ} {ℓ : Layout H}
    {r w s ε θ q γ ζ x : ℝ}
    {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

variable [NeZero L] [NeZero (3*H)]
set_option exponentiation.threshold 200000

open Wind.Plots Wind.Recorder

theorem macro_winding
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize x r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L) (hoff : ℓ.o = fun _ => 2)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε r)
    (P : CircuitPlan ℓ M C S t₀ m₀ u ε ζ rates loss copies)
    (hl : LargeBox L m r w γ ζ ℓ (212*u))
    (hγ : 0 < γ) (hζ : ζ < 1)
    (hfee : 2*surveyCost ℓ.b / (densityGain ℓ γ ζ / 4 * γ) ≤ z) (i : Axis) :
    ↑(κ+1:ℕ) * macroGain ℓ (densityGain ℓ γ ζ / 4) (densityGain ℓ γ ζ / 4 * γ) (Plots.budget ℓ.b) ≤
      exactMean squares (sizeCut (L^3) (densityGain ℓ γ ζ / 4 / 3)) L r (beta x r) i / L := by
  have hM : 0 < M := by have := P.length; have := P.start.duration; omega
  have h' := hl.dense hz (hc.quality e).strata.fits hc.mass hγ hζ
  have hp := densityGain_pos ℓ hγ hζ
  exact dense_limit (by positivity) (by positivity) hm hL i hoff hc hM E T.blocks.calendar (readout he)
    (T.blocks.ordered he) (dense_positive T E hL garden hz ho hext he hs hc e P h'
      (by positivity) hfee)

end Mott.Marked

