module

public import Sweep.MiddleBox

/-! # Conditional fair switches control a window in the full physical law -/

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
open Marked
namespace StackPanel


variable (P : StackPanel ℓ κ N M C S ε D Y) {i l u : ℕ} {δ : ℝ}
include P

omit [NeZero p] in
theorem middle (hb : Bands ℓ i u)
    (hi : κ+1 ≤ ℓ.b^i) (hn : 8*(u+1) ≤ m)
    (hm : 0 < u) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ u*δ^2)
    (ha : 0 < a) {B : ℝ} (hB : 0 < B) (t : ℕ) :
    Y.eval (fun q => (ℓ.whole L).eval (fun s =>
      Marked.count a s (place q.1) q.2 - Marked.count t s (place q.1) q.2) -
      (loadFee (radius ℓ i m) a B / ℓ.space) * (∑ x, (number q.1 x:ℝ)^2)) ≤
      B * (δ + ℓ.noise i m (ε^3) +
        (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^3))) +
      (↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space := by
  refine (P.apply _ (fun A =>
    B * (δ + ℓ.noise i m (ε^3) +
      (ℓ.fringe i m + ℓ.bulk i m * ℓ.vacancy4 (Cylinder.pad A) i)) +
      (↑(2*(κ+1)^2*rush ℓ N M t:ℕ):ℝ) / ℓ.space)
    (fun _ {_} _ _ {_} {_} {_} {_} {_} {_} h =>
      h.middle_box hb hi hn hm hd hq ha hB t)).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
  have hp := P.fraction i hb.height
  have hu : 0 ≤ ℓ.bulk i m := Nat.cast_nonneg _
  gcongr

end StackPanel
end Atlas
end Mott

