module

public import Sweep.TicketLink

/-! # A local-to-global comparison with a fixed positive reference mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p C k m : ℕ} [NeZero p]
  {A B : Weighted S} {q : Tip S p} {x y : S} {Z : ℝ}
namespace Tip

def overlap (q : Tip S p) (C k : ℕ) (A : Weighted S) :=
  q.probe C A (fun i => flag (Long k q.2 i) * lengthFrac q.2 i)

omit [DecidableEq S] in
theorem complete_square (q : Tip S p) (C k : ℕ) (A : Weighted S) (b : ℝ)
    {d : ℝ} (hd : 0 < d) :
    2*b*q.overlap C k A ≤ b^2 * (d⁻¹ * (∑ D, q.coord C k A D ^ 2)) + d*gramMass q.2 := by
  rw [overlap,← coord_dot,← global_gram,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  apply le_of_mul_le_mul_left _ hd
  have hx := sq_nonneg (b*q.coord C k A D - d*globalCoord q.2 D)
  field_simp
  nlinarith only [hx]

theorem localized (q : Tip S p) (C : ℕ) (hm : m ≤ k) (hz : 0 < Z) (A : Weighted S)
    (b : ℝ) :
    4*b*q.overlap C k A ≤
      b^2*((q.buffer m Z A)⁻¹*q.sumLink C k A + q.localMass m A) +
        2*(q.localMass m A * gramMass q.2 + Z⁻¹*gramMass q.2) := by
  have hd := q.buffer_pos m hz A
  have hx := q.complete_square C k A b hd
  have hn := q.probe_nonneg C A (f := fun i => flag (Long k q.2 i)) (fun _ => flag_nonneg _)
  have hl := q.probe_bound C A hm
  have hu : (q.buffer m Z A)⁻¹ *
      (q.probe C A (fun i => flag (Long k q.2 i)))^2 ≤ q.localMass m A := by
    rw [← div_eq_inv_mul,div_le_iff₀ hd,sq]
    exact mul_le_mul hl (hl.trans (le_add_of_nonneg_right (inv_pos.mpr hz).le))
      hn (q.localMass_nonneg _ _)
  rw [link_gram]
  unfold buffer at *
  linarith only [hx,mul_le_mul_of_nonneg_left hu (sq_nonneg b)]

end Tip
end Mott
