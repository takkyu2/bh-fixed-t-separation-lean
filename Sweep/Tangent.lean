module

public import Sweep.PaneBound

/-! # A truncated square with a global lower bound on its tangent remainder -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain
variable {T a b c : ℝ}


def clipAt (T a : ℝ) := max (-T) (min a T)
def huber (T a : ℝ) := 2*a*clipAt T a - (clipAt T a)^2

theorem clip_range (ht : 0 ≤ T) (a : ℝ) : |clipAt T a| ≤ T := by
  rw [clipAt,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clip_same (h : |a| ≤ T) : clipAt T a = a := by
  rw [clipAt,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem huber_zero (ht : 0 ≤ T) : huber T 0 = 0 := by
  simp [huber,clip_same (show |(0:ℝ)| ≤ T by rwa [abs_zero])]

theorem clip_variation (h : |b| ≤ T) (a : ℝ) :
    0 ≤ (a-clipAt T a)*(clipAt T a - b) := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  by_cases h₁ : a < -T
  · have ha : clipAt T a = -T := max_eq_left ((min_le_left _ _).trans h₁.le)
    rw [ha]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_cases h₂ : T < a
  · have ha : clipAt T a = T := by
      rw [clipAt,min_eq_right h₂.le,max_eq_right (hl.trans hr)]
    rw [ha]
    exact mul_nonneg (by linarith) (by linarith)
  rw [clip_same (abs_le.mpr ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩),sub_self,zero_mul]

theorem huber_remainder (ht : 0 ≤ T) (a b : ℝ) :
    (clipAt T b - clipAt T a)^2 ≤ huber T b - huber T a - 2*clipAt T a*(b-a) := by
  unfold huber
  linarith only [clip_variation (clip_range ht a) b]

theorem huber_top (ht : 0 ≤ T) (a b : ℝ) : huber T a - huber T b ≤ 2*T*|a-b| := by
  have he : 2*clipAt T a*(a-b) ≤ 2*T*|a-b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (clip_range ht a)
      zero_le_two) (abs_nonneg _)
  linarith only [he,huber_remainder ht a b,sq_nonneg (clipAt T b-clipAt T a)]

theorem huber_lip (ht : 0 ≤ T) (a b : ℝ) : |huber T a - huber T b| ≤ 2*T*|a-b| := by
  have hh := huber_top ht b a
  rw [abs_sub_comm] at hh
  exact abs_sub_le_iff.mpr ⟨huber_top ht _ _,hh⟩

theorem huber_bound (ht : 0 ≤ T) (a : ℝ) : |huber T a| ≤ 2*T*|a| := by
  simpa only [huber_zero ht,sub_zero] using huber_lip ht a 0

end Mott.Spatial
