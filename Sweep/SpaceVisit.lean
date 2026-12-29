module

public import Sweep.SpaceClip

/-! # A finite triangular Green potential for a directed kernel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {w : ℝ}

def visits (K : Matrix X X ℝ) (n : ℕ) (x y : X) := ∑ j ∈ range n, (K^j) x y
def cone (K : Matrix X X ℝ) (n : ℕ) (y x : X) := ∑ j ∈ range n, visits K j x y

theorem Markov.visits_pos (hk : Markov K) (n : ℕ) (x y : X) : 0 ≤ visits K n x y :=
  sum_nonneg fun j _ => (hk.pow j).1 _ _

theorem Markov.cone_pos (hk : Markov K) (n : ℕ) (y x : X) : 0 ≤ cone K n y x :=
  sum_nonneg fun j _ => hk.visits_pos j x y

theorem Markov.visit_grow (hk : Markov K) (x y : X) (h : m ≤ n) :
    visits K m x y ≤ visits K n x y :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun j _ _ => (hk.pow j).1 _ _

theorem Markov.cone_bounds (hk : Markov K) (n : ℕ) (y x : X) :
    n * visits K n x y ≤ cone K (2*n) y x ∧ cone K n y x ≤ n * visits K n x y := by
  constructor
  · rw [cone,two_mul,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => hk.visits_pos _ x y) ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s := range n) fun j _ => hk.visit_grow x y (Nat.le_add_right n j)
  simpa only [cone,sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range n) fun j hj => hk.visit_grow x y (mem_range.mp hj).le

theorem Markov.cone_mass (hk : Markov K) (n : ℕ) (y : X) :
    ∑ x, cone K n y x ≤ (n:ℝ)^2 := by
  refine (sum_le_sum fun x _ => (hk.cone_bounds n y x).2).trans ?_
  rw [← mul_sum]
  simp only [visits]
  rw [sum_comm]
  simp only [(hk.pow _).2.2,sum_const,card_range,nsmul_eq_mul,mul_one,sq,le_refl]

theorem cone_identity (K : Matrix X X ℝ) (n : ℕ) (y x : X) :
    cone K n y x - (K *ᵥ cone K n y) x = n * ((1 : Matrix X X ℝ) x y) - visits K n x y := by
  have hh : (K *ᵥ cone K n y) x = ∑ j ∈ range n, ∑ i ∈ range j, (K^(i+1)) x y := by
    simp only [Matrix.mulVec,dotProduct,cone,visits,mul_sum,pow_succ',Matrix.mul_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hh,cone,← sum_sub_distrib]
  have ht (j : ℕ) : visits K j x y - (∑ i ∈ range j, (K^(i+1)) x y) =
      (1 : Matrix X X ℝ) x y - (K^j) x y := by
    have he := sum_range_succ' (fun i => (K^i) x y) j
    rw [sum_range_succ,pow_zero] at he
    unfold visits
    linarith only [he]
  simp_rw [ht]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,visits]

end Sweep.Chain
