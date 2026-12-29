module

public import Sweep.StackRare
public import Mott.Panel

/-! # Averaged short arcs for a fixed number of physical time intervals -/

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

variable {κ : ℕ}
structure StackPanel (ℓ : Layout H) (κ N M C S : ℕ) (ε D : ℝ) (Y : Weighted (Tip (Site L) p)) where
  zone : ℓ.zoned L
  costs : Costs ℓ M C S ε
  histories : Weighted (Fin (κ+1) → Point → Prop)
  mass : histories.total = 1
  fraction : ∀ k ≤ ℓ.n, histories.eval (fun A => ℓ.vacancy4 (Cylinder.pad A) k) ≤ ℓ.risk k D (ε^3)
  apply : ∀ (f : Tip (Site L) p → ℝ) (g : (Fin (κ+1) → Point → Prop) → ℝ),
    (∀ A, StackApplies ℓ κ N M C S ε f g A) → Y.eval f ≤ histories.eval g

namespace StackPanel

section
variable [NeZero (3*H)] [NeZero K] {Q V l₀ : ℕ} {s q : ℝ}

def actual (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hl : 2*H ≤ l₀+1)
    (ht : κ+1 ≤ ℓ.b^ℓ.n) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε) : StackPanel ℓ κ N M C S ε D P.law where
  zone := hz
  costs := hc
  histories := (P.histories K).push
    (ℓ.stackOutcome garden E T.blocks.calendar hk hL (hs.plan.run (readout he))
      (hs.plan.run ((reflectTime N M).trans (readout he))) θ)
  mass := (Weighted.push_total _ _).trans (P.histories_total hp)
  fraction k ha := by
    rw [Weighted.push_eval]
    exact P.stack_fraction hp hv hd T E hl hk hL hn hm garden hz hu hext _ _ hc ht ha
  apply f g ha := by
    rw [Weighted.push_eval]
    exact P.stack_conditional E T.blocks.calendar hk hL hp garden
      (α := readout he) (fun _ _ h => T.blocks.ordered he h) hs hz hc hb hh ha

end

variable (P : StackPanel ℓ κ N M C S ε D Y) {i l u : ℕ} {δ : ℝ}
include P

theorem early (hl : l ≤ ℓ.d) (hk : k ≤ l) (hb : Bands ℓ i u)
    (hi : κ+1 ≤ ℓ.b^i) (hn : 8*(u+1) ≤ m)
    (hm : 0 < u) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ u*δ^2)
    (v w : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z =>
      z.1.early t (ℓ.small L l k v z.2) (ℓ.small L l k w z.2)) ≤
      δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
      ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^3)) +
      ℓ.factor l k * ((↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space) := by
  rw [Weighted.paired_eval]
  refine (P.apply _ (fun A =>
    δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
    ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.vacancy4 (Cylinder.pad A) i) +
    ℓ.factor l k * ((↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space))
    (fun _ {_} _ _ {_} {_} {_} {_} {_} {_} h => h.early hb hi hn hm hd hq hl hk v w t)).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
  have hp := P.fraction i hb.height
  have hf := ℓ.factor_nonneg l k
  have hu : 0 ≤ ℓ.bulk i m := Nat.cast_nonneg _
  gcongr

end StackPanel
end Atlas
end Mott

