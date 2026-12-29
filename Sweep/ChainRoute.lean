module

public import Sweep.ChainCost

/-! # Cubic heat bound from finite geometric witnesses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {Y : Type} [Fintype Y] {Q L : ℕ} {U : Finset X} {s : X → Site L} {b : Site L → X}

theorem Local.compare {f g : Y → X} (h : Local K Q f g) (hk : Markov K) (u : X → ℝ) :
    ∑ z, (u (f z) - u (g z))^2 ≤ ((2*Q^3:ℕ):ℝ) * energy K u := by
  obtain ⟨W,hw,ho,hc⟩ := h
  have he (z) : (u (f z) - u (g z))^2 ≤
      (Q:ℝ) * Q * ∑ x ∈ W z, fee K u x := by
    exact ((hc z).bound hk u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw z)) (Nat.cast_nonneg Q))
      (sum_nonneg fun _ _ => hk.fee_pos u _))
  refine (sum_le_sum fun z _ => he z).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (overlap W ho _ (hk.fee_pos u)) (by positivity)).trans_eq ?_
  rw [sum_fee]
  push_cast
  ring

def Chart (K : Matrix X X ℝ) (s : X → Site L) (b : Site L → X) (Q : ℕ) :=
  1 ≤ Q ∧ Crowded s Q ∧ Crowded b Q ∧ Local K Q id (b ∘ s) ∧
    Local K Q (fun z : Axis × Site L => b (ahead z.2 z.1)) (fun z => b z.2)

theorem Chart.compare (h : Chart K s b Q) (hk : Markov K) :
    Compare K s b (2*Q^3) := by
  have hq : Q ≤ 2*Q^3 := le_trans
    (le_self_pow₀ h.1 (show (3:ℕ) ≠ 0 by decide)) (by omega)
  refine ⟨h.1.trans hq,fun z => (h.2.1 z).trans hq,fun x => (h.2.2.1 x).trans hq,
    h.2.2.2.1.compare hk,fun u => ?_⟩
  have ht := h.2.2.2.2.compare hk u
  rw [Fintype.sum_prod_type] at ht
  exact ht

variable [DecidableEq X] [NeZero L] {r : ℕ}

theorem Chart.return_bound (h : Chart K s b Q) (hk : Markov K)
    (hr : 1 ≤ r) (hl : r ≤ L) (hj : 2 * clock (3*(2*Q^3)^2) r ≤ j)
    (hp : ∀ x y, 0 ≤ A x y) (hu : ∀ x y, A x y ≤ slow K x y) (x y : X) :
    (A^j) x y ≤ 512128 * ((2*Q^3:ℕ):ℝ)^3 / (r:ℝ)^3 := by
  have hc := h.compare hk
  have ha : (1:ℝ) ≤ 256064 * ((2*Q^3:ℕ):ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hc.1))
  have hb : 1 ≤ 3*(2*Q^3)^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hc.1)
  exact ((hc.nash hk).heat_killed hk ha hb hr hl hj hp hu x y).trans_eq (by ring)

end Sweep.Chain
