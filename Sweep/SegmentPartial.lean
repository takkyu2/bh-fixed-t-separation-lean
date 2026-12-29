module

public import Sweep.SegmentDeficit

/-! # Uniform discrepancy over every segment of every orbit on a finite box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast


def uneven (q : Tip (Site L) p) (A : Weighted (Site L)) :=
  Spray.peak q.2 (fun i => light q.1 A i - 1/p)

omit [NeZero L] in
theorem payment (q : Tip (Site L) p) (A : Weighted (Site L))
    {I : Finset (Fin p)} (hi : Spray.Segment q.2 I) :
    (intensity q.1 A I - portion I)^2 ≤ uneven q A := by
  have he : (∑ _i ∈ I, (1:ℝ)/p) = portion I := by
    rw [sum_const,nsmul_eq_mul,portion,mul_one_div]
  rw [← he,intensity,← sum_sub_distrib]
  exact hi.le _

omit [NeZero L] in
theorem payment_gap (q : Tip (Site L) p) (A B : Weighted (Site L))
    {I : Finset (Fin p)} (hi : Spray.Segment q.2 I) :
    (intensity q.1 A I - intensity q.1 B I)^2 ≤ 36 * gap q A B := by
  rw [intensity,intensity,← sum_sub_distrib]
  exact hi.control _

theorem uneven_shift (s : ℕ) (X : Point) :
    P.law.eval (fun q => uneven q (boxLaw L s X)) =
      P.law.eval (fun q => uneven q (boxLaw L s 0)) := by
  let F := fun (Z : Point) (x : Config (Site L) (L^3)) (σ : Wiring (L^3)) =>
    Spray.peak σ (fun i => point (boxLaw L s Z) (x i) - 1/((L^3:ℕ):ℝ))
  have hf (Z) : invariant (F Z) := fun x τ σ =>
    Spray.peak_conj τ σ (fun i => point (boxLaw L s Z) (x i) - 1/((L^3:ℕ):ℝ))
  have hh := stationarity P (hf 0) (hf (0+X))
    (advance L s X) (by intro x σ; simp only [F,point_add])
  rw [zero_add] at hh
  exact hh

theorem intensity_mix (u : Occ (Site L) p) (hs : 0 < s) (hc : 0 < c)
    (I : Finset (Fin p)) :
    (unif (Site c)).eval (fun i => intensity u (boxLaw L s (child c 0 i)) I) =
      intensity u (boxLaw L (s*c) 0) I := by
  unfold intensity light point
  rw [Weighted.eval_sum]
  exact sum_congr rfl fun i _ => (boxLaw_mul L hs hc _ _).symm

theorem partial_grid (q : Tip (Site L) (L^3)) (hs : 0 < s) (hc : 0 < c)
    (hl : s*c ≤ L) (hh : L ≤ s*(c+1)) :
    uneven q (boxLaw L s 0) ≤ 72 * (unif (Site c)).eval
      (fun i => gap q (boxLaw L s 0) (boxLaw L s (child c 0 i))) +
      2 * (8*(1+7/(c:ℝ)-stock q.1 (boxLaw L (s*c) 0)) + 7*(7/(c:ℝ))) := by
  let _ : NeZero c := ⟨hc.ne'⟩
  let U := unif (Site c)
  let A := boxLaw L s 0
  let B i := boxLaw L s (child c 0 i)
  let D := boxLaw L (s*c) 0
  apply Spray.peak_le
  intro I hi
  have he : (∑ _i ∈ I, (1:ℝ)/((L^3:ℕ):ℝ)) = portion I := by
    rw [sum_const,nsmul_eq_mul,portion,mul_one_div]
  rw [sum_sub_distrib,he]
  have hp : 7/(c:ℝ) ≤ 7 := div_le_self (by norm_num) (Nat.one_le_cast.mpr hc)
  have hm := deficit (sparse_zero hl) (cover_ratio hs hc hh) (by positivity) hp q.1 I
  have hu := U.square_mean (unif_total _)
    (fun i => intensity q.1 A I - intensity q.1 (B i) I)
  have ht := hu.trans (U.eval_mono (fun i _ => payment_gap q A (B i) hi))
  rw [U.eval_sub,U.const_eval (unif_total _),U.eval_mul,intensity_mix q.1 hs hc] at ht
  change (intensity q.1 A I - portion I)^2 ≤ 72*U.eval (fun i => gap q A (B i)) + _
  unfold D A B U at *
  linarith only [ht,hm,sq_nonneg (intensity q.1 (boxLaw L s 0) I -
    2 * intensity q.1 (boxLaw L (s*c) 0) I + portion I)]

end Mott.Profile
