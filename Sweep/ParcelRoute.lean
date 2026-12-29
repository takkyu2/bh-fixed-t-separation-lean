module

public import Sweep.ParcelUnion

/-! # An explicit upper bound for the mean square of the physical cycle profiles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack
variable {κ C₀ S n h : ℕ} {Y : Weighted (Tip (Site L) p)}
  {U : Plan} {he : n ≤ l}

structure Route (ℓ : Layout H) (h m M C k : ℕ) (ε : ℝ) where
  small : Plan
  large : Plan
  n : ℕ
  l : ℕ
  size : n ≤ l
  step : h ≤ l
  depth : l ≤ ℓ.d
  high : small.j ≤ ℓ.n
  cost : upperLoss ℓ.b l n 1 (ε^15) ≤ ε^15
  fits : Fit small (ℓ.resize size) m M C k
  fits' : Fit large ℓ m M C k
  room : 1/(ℓ.sideAt h:ℝ)^3 ≤ small.η
  room' : 1/(ℓ.sideAt l:ℝ)^3 ≤ large.η

def Route.penalty (G : Route ℓ h m M C k ε) (a : ℕ) (D : ℝ) :=
  G.small.bound (ℓ.resize G.size) m M C a ε (ℓ.risk G.small.j D (ε^3)) +
    G.large.bound ℓ m M C a ε (ℓ.risk G.large.j D (ε^3))

set_option maxHeartbeats 800000 in
theorem Route.bound (G : Route ℓ h (κ+1) M C k ε) (P : StackPanel ℓ κ N M C₀ S ε D Y)
    (hc : 0 < C) (ha : a ≤ k) {x : ℝ}
    (hT : tame Y ℓ h C a k (G.small.rad ℓ) θ x)
    (hU : tame Y ℓ h C a k (G.large.rad ℓ) θ x) :
    Y.eval (dispersion ℓ h) ≤ 2 * (G.penalty a D + 4*x) := by
  have hh := Y.eval_mono fun q _ => combine G.depth G.step G.size q G.small G.large C a k θ
  rw [Y.eval_mul,Y.eval_add,Y.eval_add,Y.eval_add,Y.eval_add,Y.eval_add] at hh
  have hi := panel_inner P G.fits hc ha θ G.depth G.step G.high G.cost G.room
  have ho := panel_outer P G.fits' hc ha θ G.depth G.room'
  have hx := G.step.trans G.depth
  refine hh.trans ?_
  rw [show G.penalty a D + 4*x = G.penalty a D + (x+x) + (x+x) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hi ho)
    (add_le_add (hT.pay hx le_rfl) (hT.pay G.depth G.step)))
    (add_le_add (hU.pay G.depth G.step) (hU.pay le_rfl hx))) zero_le_two

end Mott.Profile
