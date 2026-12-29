module

public import Sweep.Census

/-! # Size bias and tail under the actual random labeling, at fixed history -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Book
set_option synthInstance.maxSize 512


open Sweep Short
open scoped Fin.CommRing
variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
  {s : Port p n m} {x y : Site L} {t : Stamp n m} {i : B.Mark}
  {π : Reel p n m} {c : Toss B.Mark}


variable [NeZero L] [Fintype τ]

def tailFactor (R k : ℕ) : ℝ :=
  (2/Geo.toll R) * Real.exp (-(Geo.toll R/2)*(k:ℝ))

theorem tailFactor_pos (R k : ℕ) : 0 < tailFactor R k :=
  mul_pos (div_pos (by norm_num) (Geo.toll_pos _)) (Real.exp_pos _)

theorem size_bias (c : Toss B.Mark) (R k : ℕ) (x : Site L) :
    (initial B.z x:ℝ) * flag ((k:ℝ) < B.inhabitants c x) ≤
      tailFactor R k * B.census c R x := by
  rw [census_eq]
  by_cases h : (k:ℝ) < B.inhabitants c x
  · rw [flag_one h,mul_one]
    have he : (initial B.z x:ℝ) ≤ B.inhabitants c x := single_le_sum
      (f := fun y => (initial B.z y:ℝ)) (fun _ _ => Nat.cast_nonneg _) Geo.patch_mem
    have hp := Geo.toll_pos R
    rw [tailFactor,mul_assoc,← Real.exp_add,div_mul_eq_mul_div,le_div_iff₀ hp]
    have hu := mul_le_mul_of_nonneg_left he hp.le
    have hv := mul_le_mul_of_nonneg_left h.le hp.le
    linarith only [hu,hv,Real.add_one_le_exp (-(Geo.toll R/2)*(k:ℝ) +
      Geo.toll R * B.inhabitants c x)]
  rw [flag_zero h,mul_zero]
  exact mul_nonneg (tailFactor_pos _ _).le (Real.exp_pos _).le

variable [NeZero p]

theorem tail_active (ha : B.Aligned π) (c : Toss B.Mark) (R k : ℕ) :
    Marked.mass k (turn (B.contacts.replace c π)) ≤
      tailFactor R k * ((∑ x, B.census c R x) / p) := by
  rw [Marked.mass,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f := fun x => flag ((k:ℝ) < B.inhabitants c x)
  have he : ∑ j, flag (Long k (turn (B.contacts.replace c π)) j) ≤ ∑ j, f (home B.chart j) := by
    refine sum_le_sum fun i _ => flag_mono fun h' => ?_
    exact (Nat.cast_lt.mpr h').trans_le (B.orbit_size ha c i)
  rw [home_sum] at he
  rw [mul_sum]
  exact he.trans (sum_le_sum fun x _ => B.size_bias c R k x)

variable [DecidableEq τ]

theorem tail_spool (R k : ℕ) :
    (spool B.slots B.z).eval (fun π =>
      expandTip (fun q => Marked.mass k q.2) (initial B.z) (turn π)) ≤
      tailFactor R k * ((∑ x, Neutral.weigh (Geo.hood L) space
        (fun y => Geo.toll R*(excess y:ℝ)) x R (pool B.cal B.two n L) B.bag) / p) := by
  rw [← B.align_law,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [B.observable]
  refine le_trans ((fair B.Mark).law.eval_mono (fun c _ => B.tail_active ht c R k)) ?_
  rw [Weighted.eval_mul,Weighted.eval_div,Weighted.eval_sum _ _ (fun x c => B.census c R x)]
  simp only [census,B.marker_eq,le_refl]

end Mott.Book
