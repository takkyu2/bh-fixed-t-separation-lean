module

public import Sweep.SprayGram
public import Mott.Sample

/-! # Adding random probes to a forced set of cuts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {w : α → ℝ} {t K η : ℝ}

structure Fits (P : Finset α) (w : α → ℝ) (t K η : ℝ) : Prop where
  rate : 0 < t
  cap : 0 ≤ K
  point : ∀ i, t * |w i| ≤ 1
  total : ∑ i, |w i| ≤ K
  amount : 1 ≤ t*η
  small : η ≤ 1
  forced : P.card ≤ t * η

def red (w : α → ℝ) := univ.filter fun i => 0 ≤ w i

theorem sign_abs (w : α → ℝ) (i : α) :
    |w i| * signAt (red w) (red w)ᶜ i = w i := by
  by_cases hi : 0 ≤ w i
  · simp [signAt,flag,red,hi,not_lt.mpr hi,abs_of_nonneg hi]
  simp [signAt,flag,red,hi,not_le.mp hi,abs_of_neg (not_le.mp hi)]

theorem size (P : Finset α) : ∑ i, flag (i ∈ P) = P.card := by
  calc
    _ = ∑ _i ∈ univ.filter (fun i => i ∈ P), (1:ℝ) := by
      rw [sum_filter]; exact sum_congr rfl fun i _ => by by_cases h : i ∈ P <;> simp [flag,h]
    _ = _ := by simp

namespace Fits
variable (h : Fits P w t K η)

include h in
omit [DecidableEq α] in
theorem positive : 0 < η := pos_of_mul_pos_right (zero_lt_one.trans_le h.amount) h.rate.le

def draw (h : Fits P w t K η) : Spray α where
  p i := if i ∈ P then 1 else t*|w i|
  bounds i := by
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact ⟨mul_nonneg h.rate.le (abs_nonneg _),h.point i⟩

theorem sign (i : α) :
    |t*w i - h.draw.p i * signAt (red w) (red w)ᶜ i| ≤ flag (i ∈ P) := by
  conv_lhs =>
    arg 1; lhs; rw [← sign_abs w i,← mul_assoc]
  rw [← sub_mul,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (sign_unit _ _ _)).trans ?_
  simp only [draw,flag]
  split
  · exact abs_le.mpr ⟨by linarith only [mul_nonneg h.rate.le (abs_nonneg (w i))],
      by linarith only [h.point i]⟩
  simp

theorem total_p : ∑ i, h.draw.p i ≤ t*(K+1) := by
  have hp (i) : h.draw.p i ≤ t*|w i| + flag (i ∈ P) := by
    simp only [draw,flag]; split
    · exact le_add_of_nonneg_left (mul_nonneg h.rate.le (abs_nonneg _))
    rw [add_zero]
  refine (sum_le_sum (s := univ) fun i _ => hp i).trans ?_
  rw [sum_add_distrib,← mul_sum,size,mul_add,mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_left h.total h.rate.le)
    (h.forced.trans (mul_le_of_le_one_right h.rate.le h.small))

theorem size_law (D : Spray α) : D.law.eval (fun y => ((marks y).card:ℝ)) = ∑ i, D.p i := by
  simp_rw [← size]
  rw [D.law.eval_sum univ (fun i y => flag (i ∈ marks y))]
  refine sum_congr rfl fun i _ => ?_
  rw [← D.resample i]
  refine (D.law.eval_congr (g := fun _ => D.p i) (fun y _ => ?_)).trans
    (by simp [Weighted.eval_const])
  simp [both,setBit,flag]

theorem supported (y : Toss α) (hy : y ∈ h.draw.law.positive.dom) :
    P ⊆ marks y ∧ ∀ i ∈ marks y, i ∉ P → w i ≠ 0 := by
  have hr (i) : h.draw.coin i (y i) ≠ 0 := fun he =>
    (mem_filter.mp hy).2 (prod_eq_zero (mem_univ i) he)
  constructor
  · intro i hi
    by_contra hn
    simp only [marked,Bool.not_eq_true] at hn
    exact hr i (by simp [coin,draw,hn,hi])
  intro i hi hn he
  exact hr i (by simp [coin,draw,marked y i |>.mp hi,hn,he])

end Fits
end Spray
end Mott
