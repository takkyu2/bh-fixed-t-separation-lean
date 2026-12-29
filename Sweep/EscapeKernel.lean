module

public import Sweep.EscapeDelay

/-! # Green function at the endpoint of a long redirection -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {L Q t N : ℕ} {R : Matrix X X ℝ} {d : ℝ}

open Mott (separation sep_triangle sep_self)
variable [NeZero L] {s : X → Site L} {b : Site L → X}


def returnFee (L Q N t : ℕ) (r : ℝ) :=
  entranceCost Q / t * ((N:ℝ)+1) + (512128 * (Q:ℝ)^3 / (L:ℝ)^3) / r

theorem returnFee_nonneg (L Q N t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ returnFee L Q N t r := by
  have := entrance_pos Q
  unfold returnFee
  positivity

theorem Renew.entry_bound (h : Renew d K R) (hk : Markov K) (hd : 0 ≤ d) (he : d < 1)
    {a : ℝ} (hA : ∀ z, A z y ≤ a) (x : X) :
    (R*A) x y ≤ a/(1-d) := by
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun v => (R*A) v y) ⟨x,mem_univ _⟩
  have hu : (K*(R*A)) z y ≤ (R*A) z y := by
    rw [Matrix.mul_apply]
    exact (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hz w (mem_univ _)) (hk.1 z w)).trans_eq
      (by rw [← sum_mul,hk.2.1,one_mul])
  have ht := congrArg (fun M : Matrix X X ℝ => M z y) (h.action A)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at ht
  refine (hz x (mem_univ _)).trans ((le_div_iff₀ (by linarith)).mpr ?_)
  linarith only [ht,hA z,mul_le_mul_of_nonneg_left hu hd]

theorem Compare.remote_return (h : Compare K s b Q) (hk : Markov K)
    (hf : Detached K s x t) (ht : 1 ≤ t)
    (hn : window Q L ≤ 2^N) (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) :
    R x x - 1 ≤ returnFee L Q N t (1-d) := by
  let n := window Q L
  have hm := rate_mem hd he
  rw [show R x x - 1 = (R-1) x x by simp]
  rw [hr.series hd n,returnFee]
  refine add_le_add ?_ ?_
  · have hh := mul_le_mul_of_nonneg_left (dyadic_harmonic hn)
      (div_nonneg (entrance_pos Q) (Nat.cast_nonneg t))
    rw [mul_sum] at hh
    refine le_trans (sum_le_sum fun j hj => ?_) hh
    refine le_trans ?_ (h.delay hk hf ht (mem_range.mp hj))
    exact mul_le_of_le_one_left ((hk.mul (hk.slow_markov.pow j)).1 x x)
      (by linarith [pow_le_one₀ hm.1 hm.2.le (n := j+1)])
  have ht : ∀ z, (slow K ^ n) z x ≤ 512128 * (Q:ℝ)^3 / (L:ℝ)^3 :=
    fun z => h.range_heat hk (NeZero.pos L) le_rfl (window_eq Q L).ge z x
  have hv := hr.entry_bound hk (by linarith) he ht x
  rw [sub_mul,one_mul,Matrix.sub_apply]
  have hy : 0 ≤ 512128 * (Q:ℝ)^3 / (L:ℝ)^3 / (1-d) :=
    div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_left
    ((sub_le_self _ ((hk.slow_markov.pow n).1 x x)).trans hv)
      (pow_nonneg hm.1 n)).trans (mul_le_of_le_one_left hy (pow_le_one₀ hm.1 hm.2.le))

end Sweep.Chain
