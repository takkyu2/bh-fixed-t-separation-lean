module

public import Sweep.ChainRadius

/-! # Power decay for the constant spatial component of the short trace -/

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

def returnCost (s : X → Site L) (Q : ℕ) (q : X → ℝ) :=
  86 * 512128 * 80^3 * (Q:ℝ)^6 * allowance s q Q

omit [DecidableEq X] in
theorem Compare.return_pos (h : Compare K s b Q) (q : X → ℝ) : 0 ≤ returnCost s Q q :=
  mul_nonneg (by positivity) ((square_pos q).trans (h.allow q))

theorem Compare.bridge_bound (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ)
    (hn : n ≤ window Q L) :
    (Real.sqrt n)^3 * bridge K q n ≤ returnCost s Q q * n := by
  obtain ⟨r,hr,hl,hu,hv⟩ := radius hn
  let a := 512128 * (Q:ℝ)^3 / (r:ℝ)^3
  have hh (j : ℕ) (hj : n ≤ 2*j+1) (x y : X) : (slow K ^ j) x y ≤ a := by
    rcases hv with hv|hv
    · refine ((hk.slow_markov.pow j).le_one x y).trans ?_
      have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
      simp only [a,hv,Nat.cast_one,one_pow,div_one]
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)
    exact h.range_heat hk hr hl (by omega) x y
  have hb := bridge_join hk q (hh (n/2) (by omega)) (hh (n-n/2) (by omega))
  rw [Nat.add_sub_of_le (show n/2 ≤ n by omega)] at hb
  have hc := add_le_add (h.cost_bound hk q (show n/2 ≤ window Q L by omega))
    (h.cost_bound hk q (show n-n/2 ≤ window Q L by omega))
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le (show n/2 ≤ n by omega)] at hc
  have ha : 0 ≤ a := by unfold a; positivity
  have hw : 0 ≤ bridge K q n := sum_nonneg fun _ _ =>
    walk_pos hk _ _ _ _ (fun _ => sq_nonneg _)
  refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 3)
    (hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))) hw (by positivity)).trans ?_
  have ht : (80*Q*(r:ℝ))^3 * (2*a * (n * (43*allowance s q Q))) =
      86 * 512128 * 80^3 * (Q:ℝ)^6 * allowance s q Q * n := by
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    unfold a
    field_simp
    ring
  exact ht.le

theorem Compare.rooted_decay (h : Compare K s b Q) (hk : Markov K) (hf : Lift K q p L)
    (hn : n+1 ≤ window Q L) :
    L * Real.sqrt (n+1:ℝ)^3 * |rooted K q n| ≤ returnCost s Q q := by
  have hh := h.bridge_bound hk q hn
  rw [Nat.cast_succ] at hh
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (n+1:ℝ))]
  linarith only [hh,mul_le_mul_of_nonneg_left (hf.rooted_bound hk n)
    (by positivity : 0 ≤ Real.sqrt (n+1:ℝ)^3)]

end Sweep.Chain
