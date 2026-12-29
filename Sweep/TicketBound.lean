module

public import Sweep.TicketAverage

/-! # A finite-mesh upper bound on the probability of a common cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {L J p : ℕ} [NeZero L] {h t r : ℝ}

open Tip Atlas BoxGrid
variable {H C k m l : ℕ} {ℓ : Layout H} {Z δ ξ : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) h t)

def budget (p C k : ℕ) (c b δ Z ξ v w e : ℝ) :=
  b^2 * (outlay C δ Z ξ (v-w) + v) + 2*(e + Z⁻¹) + 4*b*(fee p C k * (33*c))

set_option maxHeartbeats 1200000 in
theorem mesh_bound (hl : l ≤ ℓ.d) (hz : ℓ.zoned L) (hL : 3 ≤ L)
    (ht : Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l ^ 3)
      k (2*m) t r Z δ) (hZ : 0 < Z) (hm : 2*m ≤ k) (hu : rapid P ℓ l k ξ)
    (hc : 0 < C) {c : ℝ} (hp : ((L^3:ℕ):ℝ) ≤ c*ℓ.space) {b : ℝ} (hb : 0 ≤ b) :
    2*b*P.law.eval (fun q => gramMass q.2) ≤
      budget (L^3) C k c b δ Z ξ (P.law.eval (fun q => mass m q.2))
        (P.law.eval (fun q => mass k q.2)) (P.law.eval (fun q => |mass m q.2 - b|)) := by
  have hlower := overlap_bound P hz hc k hp
  have hupper := averaged_local P hl C (show m ≤ k by omega) hZ b
  have hh := average_drift P hl hz hL ht hZ hm hu C
  unfold budget
  linarith only [hupper,mul_le_mul_of_nonneg_left hh (sq_nonneg b),mixed_le P m b,
    mul_le_mul_of_nonneg_left hlower (show 0 ≤ 4*b by positivity)]

end Mott.Marked
