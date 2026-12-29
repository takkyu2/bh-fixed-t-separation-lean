module

public import Sweep.LoadBounded

/-! # Removing both observational cutoffs with the exponential occupation estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


variable [NeZero K] [NeZero L] {c : ℝ}
    (H : Dilute (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)))
    (hh : |h| ≤ 1/8) (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) h = 0)
    (hp : L^3 ≤ K) (he : Real.exp (-(R:ℝ)) ≤ ε)
    (hs : sized L m (((m+1:ℕ):ℝ)*w) ε)

theorem cube_exp {a : ℝ} (ha : 0 ≤ a) : a^3 ≤ 27 * Real.exp a := by
  have he : a ≤ 3 * Real.exp (a/3) := by linarith only [Real.add_one_le_exp (a/3)]
  refine (pow_le_pow_left₀ ha he 3).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul]
  norm_num
  ring

theorem remove_clip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    a*b ≤ c^2*(clipped c a * clipped c b) + 27/c * (Real.exp a + Real.exp b) := by
  by_cases h : max a b ≤ c
  · obtain ⟨hx,hy⟩ := max_le_iff.mp h
    rw [clipped,clipped,min_eq_left hx,min_eq_left hy,show c^2*(a/c*(b/c)) = a*b by field_simp]
    exact le_add_of_nonneg_right (by positivity)
  have hi := (clipped_unit hc ha).1
  have hj := (clipped_unit hc hb).1
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  have hh := lt_of_not_ge h
  calc
    _ ≤ max a b * max a b * max a b := by gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
    _ = (max a b)^3 := by ring
    _ ≤ _ := (cube_exp (ha.trans (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_left (by rcases max_choice a b with h|h <;> rw [h] <;>
        first | exact le_add_of_nonneg_right (Real.exp_pos _).le | exact le_add_of_nonneg_left (Real.exp_pos _).le) (by norm_num))

include H hh hz hp hs he
set_option maxHeartbeats 650000 in
theorem occupation_pair (hc : 0 < c) (hl : width R ≤ L) (x y : Site L) :
    P.law.eval (fun q => (number q.1 x:ℝ) * number q.1 y) ≤
      1 + (c^2 * mismatch m 0 0 (((m+1:ℕ):ℝ)*w) ε +
        27/c * (2 * popCost (compareCost m (((m+1:ℕ):ℝ)*w)))) +
        (c^2 * compareCost m (((m+1:ℕ):ℝ)*w))*flag (separation x y ≤ 2*R+1) := by
  have hx (a : Site L) : P.law.eval (fun q => clipped c (number q.1 a)) ∈ Set.Icc (0:ℝ) (1/c) := by
    refine ⟨P.law.eval_nonneg fun _ _ => (clipped_unit hc (Nat.cast_nonneg _)).1,?_⟩
    rw [← Profile.site_one P a,← Weighted.eval_div]
    exact P.law.eval_mono fun _ _ => div_le_div_of_nonneg_right (min_le_left _ _) hc.le
  have hv := mul_le_mul (hx x).2 (hx y).2 (hx y).1 (by positivity)
  have hu := P.law.eval_mono (fun q _ => remove_clip (Nat.cast_nonneg (number q.1 x))
    (Nat.cast_nonneg (number q.1 y)) hc)
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_add] at hu
  refine hu.trans ?_
  have ht := (clipped_pair P H hh hz hp he hs hc hl x y).trans
    (add_le_add (add_le_add hv le_rfl) le_rfl)
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg c))
    (mul_le_mul_of_nonneg_left (add_le_add (exp_site P H hh hz hp hs x)
      (exp_site P H hh hz hp hs y)) (by positivity : 0 ≤ 27/c))).trans_eq ?_
  have hcc : c^2*(1/c*(1/c)) = 1 := by field_simp
  linarith only [hcc]

end Mott.Tags
