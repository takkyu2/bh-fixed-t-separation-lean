module

public import Sweep.StackPanel
public import Sweep.TicketEarly
public import Sweep.TicketBound

/-! # Short arc errors for the reciprocal weight at the physical mesh -/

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
namespace StackPanel

variable (P : StackPanel ℓ κ N M C S ε D Y) {i l u : ℕ} {δ : ℝ}
include P

theorem sudden (a₁ a₂ : ℕ) (hl : l ≤ ℓ.d) (hk : k ≤ l) (hb : Bands ℓ i u)
    (hi : κ+1 ≤ ℓ.b^i) (hn : 8*(u+1) ≤ m)
    (hm : 0 < u) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ u*δ^2)
    (v w : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z =>
      z.1.sudden t a₁ a₂ (ℓ.small L l k v z.2) (ℓ.small L l k w z.2)) ≤
      δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
      ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^3)) +
      ℓ.factor l k * ((↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space) := by
  rw [Weighted.paired_eval]
  refine (P.apply _ (fun A =>
    δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
    ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.vacancy4 (Cylinder.pad A) i) +
    ℓ.factor l k * ((↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space))
    (fun _ {_} _ _ {_} {_} {_} {_} {_} {_} h => h.sudden_bound a₁ a₂ hb hi hn hm hd hq hl hk v w t)).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
  have hp := P.fraction i hb.height
  have hf := ℓ.factor_nonneg l k
  have hu : 0 ≤ ℓ.bulk i m := Nat.cast_nonneg _
  gcongr

end StackPanel
end Atlas
namespace Marked
variable {κ i u l J : ℕ} {D δ t : ℝ}

set_option maxHeartbeats 600000 in
theorem rapid_estimate (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (F : StackPanel ℓ κ N M C S ε D P.law) (hl : l ≤ ℓ.d) (hb : Bands ℓ i u)
    (hi : κ+1 ≤ ℓ.b^i) (hn : 8*(u+1) ≤ m)
    (hm : 0 < u) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ u*δ^2) (t₁ : ℕ) :
    rapid P ℓ l t₁ (δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt l:ℝ)^3 +
      (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^3)) +
      (↑(2*(κ+1)^2*rush ℓ N M t₁:ℕ):ℝ) / ℓ.space) := by
  intro a₁ a₂
  let v : ℓ.Offset l l := Classical.arbitrary _
  have hx := F.sudden a₁ a₂ hl (le_refl l) hb hi hn hm hd hq v v t₁
  rw [inner_same,show ℓ.factor l l = 1 by simp [Layout.factor],one_mul,one_mul] at hx
  exact hx

end Marked
end Mott
