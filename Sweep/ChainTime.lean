module

public import Sweep.ChainScale

/-! # The cubic return scale and deterministic long-time trace bound -/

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

def cutoff (Q L : ℕ) := clock (3*Q^2) L
def dispersal (Q L : ℕ) := 512128 * (Q:ℝ)^3 / (L:ℝ)^3

theorem Compare.mix (h : Compare K s b Q) (hk : Markov K) (hj : cutoff Q L ≤ j) :
    Uniform (slow K ^ j) (dispersal Q L) := by
  have ha : (1:ℝ) ≤ 256064 * (Q:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast h.1))
  have hb : 1 ≤ 3*Q^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.1)
  have he : dispersal Q L = 2 * (256064 * (Q:ℝ)^3) / (L:ℝ)^3 := by unfold dispersal; ring
  rw [he]
  exact ⟨(h.nash hk).row hk ha hb (NeZero.pos L) le_rfl hj,
    (h.nash hk).column hk ha hb (NeZero.pos L) le_rfl hj⟩

theorem Compare.return_sq (h : Compare K s b Q) (hk : Markov K) (hj : cutoff Q L ≤ j) :
    Chain.square (fun x => (slow K ^ (2*j)) x x) ≤ 512128^2 * (Q:ℝ)^7 / (L:ℝ)^3 := by
  have ht := hk.slow_markov.pow (2*j)
  have hu := h.mix hk hj
  have hw (x : X) : (slow K ^ (2*j)) x x ≤ dispersal Q L := by
    rw [two_mul,pow_add]
    linarith only [entry (slow K ^ j) (slow K ^ j) x x,hu.1 x,hu.2 x]
  have hh := sum_le_sum (s := univ) fun x _ => pow_le_pow_left₀ (ht.1 x x) (hw x) 2
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right h.count (sq_nonneg _)).trans_eq ?_)
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold dispersal
  field_simp

theorem Compare.smoothed (h : Compare K s b Q) (hk : Markov K) (hj : cutoff Q L ≤ j)
    (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) :
    screen K L (fun x => smooth R (slow K ^ (2*j)) d x x) ≤
      512 * 512128^2 * (Q:ℝ)^11 / L := by
  rw [two_mul,pow_add]
  have hc := (hr.slow_comm (by linarith only [hd])).pow_right j
  refine (hr.screen_bound hk hd he (h.gap hk) (by positivity)
    (hk.slow_markov.pow j) (h.mix hk hj) (by unfold dispersal; positivity) hc L).trans ?_
  exact screen_scale (by exact_mod_cast NeZero.pos L) (by exact_mod_cast h.1) h.count rfl rfl

end Sweep.Chain
