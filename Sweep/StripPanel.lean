module

public import Sweep.DualRare
public import Mott.Panel

/-! # A uniform conditional panel for arbitrary exterior length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero p]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
namespace Atlas
variable {Y : Weighted (Tip (Site L) p)} {D : ℝ}

structure StripPanel (ℓ : Layout H) (N M C S : ℕ) (ε D : ℝ) (Y : Weighted (Tip (Site L) p)) where
  zone : ℓ.zoned L
  costs : Costs ℓ M C S ε
  histories : Weighted (Point → Prop)
  mass : histories.total = 1
  fraction : ∀ k ≤ ℓ.n, histories.eval (fun A => ℓ.vacancy A k) ≤ ℓ.risk k D (ε^15)
  apply : ∀ (f : Tip (Site L) p → ℝ) (g : (Point → Prop) → ℝ),
    (∀ A, StripApplies ℓ N M C S ε f g A) → Y.eval f ≤ histories.eval g

namespace StripPanel

section
variable [NeZero (3*H)] [NeZero K] {Q V l₀ : ℕ} {s q : ℝ}

def actual (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
    (T : Timing s r q V Q b d l₀ w) (hsub : l₀ ≤ m) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε) : StripPanel ℓ N M C S ε D P.law where
  zone := hz
  costs := hc
  histories := (P.histories K).push
    (ℓ.dualOutcome garden (T.blocks.calendar.extend hsub) hk hL (hs.plan.run (readout he))
      (hs.plan.run ((reflectTime N M).trans (readout he))) θ)
  mass := (Weighted.push_total _ _).trans (P.histories_total hp)
  fraction k ha := by
    rw [Weighted.push_eval]
    exact P.dual_fraction hp hv hd T hsub hk hL hn hm garden hz hu hext _ _ hc ha
  apply f g ha := by
    rw [Weighted.push_eval]
    exact P.strip_conditional (T.blocks.calendar.extend hsub) hk hL hp garden
      (α := readout he) (fun _ _ h => T.blocks.ordered he h) hs hz hc hb hh ha

end

end StripPanel
end Atlas
end Mott

