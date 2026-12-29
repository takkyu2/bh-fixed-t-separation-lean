module

public import Sweep.ContactDensity

/-! # Comparison of physical two-point contacts with the permutation drift -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

open Tip Marks
variable [NeZero p]
  {P : Finset (Fin p)} {v w : Fin p} {n : ℕ} {N G : Wiring p → ℝ}


def err (C : ℕ) (u e : ℝ) := 2*((1/C)*e) + 2*Real.sqrt u + u

def geometric (P : Finset (Fin p)) (v w : Fin p) (n : ℕ) (G : Wiring p → ℝ) (f : Wiring p) :=
  portion (start f P n v) * portion (start f P n w) * G f

omit [NeZero L] in
theorem rank_compare (q : Tip (Site L) p) (A : Weighted (Site L)) (hc : 0 < C)
    (P : Finset (Fin p)) (v : Fin p) (n : ℕ) :
    let b := q.rankMass P v n C A
    let u := portion (start q.2 P n v)
    let t := Real.sqrt (uneven q A)
    0 ≤ b ∧ u ≤ b + t + (1/C)*energy q.1 A ∧ b ≤ u+t := by
  have ha := payment q A (Spray.segment_start q.2 P n v)
  have hb := abs_le.mp (Real.le_sqrt_of_sq_le (show
    |intensity q.1 A (start q.2 P n v) - portion (start q.2 P n v)|^2 ≤ uneven q A by
      rwa [sq_abs]))
  obtain ⟨hn,hl,ht⟩ := rank_bounds q A hc P v n
  exact ⟨hn,by linarith only [hb.1,ht],by linarith only [hb.2,hl]⟩

omit [NeZero L] in
theorem contact_compare (q : Tip (Site L) p) (A : Weighted (Site L)) (hc : 0 < C)
    (ht : Marks.Test P v w N G) (n : ℕ) :
    |geometric P v w n G q.2 - q.rankMass P v n C A * q.rankMass P w n C A * G q.2| ≤
      err C (uneven q A) (energy q.1 A) := by
  obtain ⟨hv,hv₁,hv₂⟩ := rank_compare q A hc P v n
  obtain ⟨hw,hw₁,hw₂⟩ := rank_compare q A hc P w n
  have he : 0 ≤ energy q.1 A := A.eval_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ uneven q A := Spray.peak_pos _ _
  rw [geometric,← sub_mul,abs_mul,err,← Real.sq_sqrt hu]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ht.bound _)).trans
    (density_product (portion_unit _) (portion_unit _) hv hw (Real.sqrt_nonneg _)
      (by positivity) hv₁ hw₁ hv₂ hw₂)

omit [NeZero p] [NeZero L] in
theorem mean_err {Ω : Type} (Y : Weighted Ω) (hy : Y.total = 1) (C : ℕ)
    {U E : Ω → ℝ} {u e : ℝ}
    (hn : ∀ z, 0 ≤ U z) (hu : Y.eval U ≤ u) (he : Y.eval E ≤ e) :
    Y.eval (fun z => err C (U z) (E z)) ≤ err C u e := by
  have hh := Y.square_mean hy (fun z => Real.sqrt (U z))
  simp only [Real.sq_sqrt (hn _)] at hh
  unfold err
  rw [Y.eval_add,Y.eval_add,Y.eval_mul,Y.eval_mul,Y.eval_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by positivity)) zero_le_two) (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (hh.trans hu)) zero_le_two)) hu

end Mott.Profile
