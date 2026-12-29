module

public import Sweep.ChainTelescoping

/-! # Constant spatial weight in the complete short trace -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable [DecidableEq X] [NeZero L] {s : X → Site L} {b : Site L → X}

variable {p q : X → ℝ}

theorem Compare.between (h : Compare K s b Q) (hk : Markov K) (hf : Lift K q p L)
    (hl : 2 ≤ L) (hn : n+1 ≤ window Q L) :
    L * |rooted K q n| ≤
      2 * returnCost s Q q * (drop (max (L-1) n) - drop (max (L-1) (n+1))) := by
  by_cases he : n+1 < L
  · rw [hf.rooted_zero hk he,max_eq_left (by omega : n ≤ L-1),
      max_eq_left (by omega : n+1 ≤ L-1)]
    simp
  rw [max_eq_right (by omega : L-1 ≤ n),max_eq_right (by omega : L-1 ≤ n+1)]
  have hp : 1 ≤ n := by omega
  have hd := mul_le_mul_of_nonneg_left (drop_step hp)
    (mul_nonneg (Nat.cast_nonneg L) (abs_nonneg (rooted K q n)))
  have ht := mul_le_mul_of_nonneg_right (h.rooted_decay hk hf hn)
    (sub_nonneg.mpr (drop_mono hp (Nat.le_succ _)))
  linarith only [hd,ht]

theorem Compare.short_total (h : Compare K s b Q) (hk : Markov K) (hf : Lift K q p L)
    (hl : 2 ≤ L) (hn : n ≤ window Q L) :
    (L:ℝ) * Real.sqrt L * (∑ j ∈ range n, |rooted K q j|) ≤ 4 * returnCost s Q q := by
  have hh := sum_le_sum (s := range n) fun j hj =>
    h.between hk hf hl (le_trans (mem_range.mp hj) hn)
  rw [← mul_sum,← mul_sum,sum_range_sub' (fun i => drop (max (L-1) i)),max_eq_left (Nat.zero_le _)] at hh
  have hp := h.return_pos q
  have hu := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg L)
  have ha := mul_le_mul_of_nonneg_left (drop_start hl) hp
  have hb := mul_nonneg (mul_nonneg hp (Real.sqrt_nonneg L)) (drop_pos (max (L-1) n))
  linarith only [hu,ha,hb]

theorem short_real (hd : 1/2 ≤ d) (he : d < 1) (K : Matrix X X ℝ) (q : X → ℝ) (n : ℕ) :
    ‖shortTrace K d n (fun x => q x)‖ ≤ ∑ j ∈ range n, |rooted K q j| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  have ht : ((rate d ^ (j+1) / 2:ℝ):ℂ) * testTrace (K * slow K ^ j) (fun x => q x) =
      ((rate d ^ (j+1) * rooted K q j : ℝ) : ℂ) := by
    simp only [testTrace,rooted,← Complex.ofReal_mul,← Complex.ofReal_sum]
    congr 1
    ring
  rw [ht,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (rate_mem hd he).1 _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (rate_bound hd he _).2

end Sweep.Chain
