module

public import Sweep.Parcel

/-! # Pointwise density and local crowd bounds for arbitrary spatial measures -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


def sparse (A : Weighted (Site L)) (η : ℝ) := ∀ x, point A x ≤ η

def vicinity (C R : ℕ) (η : ℝ) := ((2*R+1)^3:ℕ) * (C * η)

omit [NeZero L] in
theorem evaluate (A : Weighted (Site L)) (f : Site L → ℝ) :
    ∑ x, point A x * f x = A.eval f := by
  simp only [point,← Weighted.eval_right]
  rw [← A.eval_sum univ (fun x s => flag (x = s) * f x)]
  simp [flag]

theorem sparse_box {H : ℕ} {x₀ : Point} {ℓ : Layout H} (hz : ℓ.zoned L)
    (hx : tiles R x₀ ⊆ ℓ.plot) :
    sparse (boxLaw L R x₀) (1/(R:ℝ)^3) := by
  intro s
  rw [point,boxLaw_eval]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases he : ∃ y ∈ tiles R x₀, s = wrap L y
  · obtain ⟨y,hy,rfl⟩ := he
    rw [sum_eq_single_of_mem y hy,flag_one rfl]
    intro z hz' hn
    exact flag_zero (fun h => hn (hz.inj (hx hz') (hx hy) h.symm))
  push Not at he
  rw [sum_eq_zero (fun y hy => flag_zero (he y hy))]
  exact zero_le_one

omit [NeZero L] in
theorem per_site (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) (x : Site L) :
    ∑ i ∈ seatsAt u x, test u C A i ≤ C * point A x := by
  have hn : 0 ≤ point A x := A.eval_nonneg fun _ _ => flag_nonneg _
  by_cases h : number u x ≤ C
  · refine (sum_le_sum fun i hi => (test_bounds u C A i).2.trans_eq
      (congrArg (point A) (mem_filter.mp hi).2)).trans ?_
    rw [sum_const,nsmul_eq_mul,show (univ.filter fun i => place u i = x).card = _ from seats_count u x]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hn
  rw [sum_eq_zero (fun i hi => by simp only [test,(mem_filter.mp hi).2,h,and_false,ite_false])]
  positivity

omit [NeZero L] in
theorem localized (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L))
    (f : Site L → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ i, test u C A i * f (place u i) ≤ C * A.eval f := by
  rw [← seats_sum u,← evaluate A f,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (per_site u C A x) (hf x))
  rw [sum_mul]
  exact (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]).le

theorem adjacent (h : sparse A η) (hη : 0 ≤ η) (u : Occ (Site L) p)
    (C R : ℕ) (v : Point) :
    ∑ i, test u C A i * flag (Near R (coords (place u i)) v) ≤ vicinity C R η := by
  have hb : (univ.filter (fun x : Site L => Near R (coords x) v)).card ≤ (2*R+1)^3 := by
    refine le_trans ?_ (ball_card R v)
    refine card_le_card_of_injOn coords (fun x hx => mem_ball.mpr (Near.symm (mem_filter.mp hx).2)) ?_
    intro x _ y _ he
    simpa using congrArg (wrap L) he
  refine (localized u C A (fun x => flag (Near R (coords x) v)) (fun _ => flag_nonneg _)).trans ?_
  rw [← evaluate]
  simp only [flag,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (Nat.cast_nonneg C)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)

end Mott.Profile
