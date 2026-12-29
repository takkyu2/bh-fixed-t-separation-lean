module

public import Sweep.ChainShort

/-! # Constant spatial displacement in the renewal trace, including the short bridges -/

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

theorem Compare.short_bound (h : Compare K s b Q) (hk : Markov K) (hf : Lift K q p L)
    (hl : 2 ≤ L) (hd : 1/2 ≤ d) (he : d < 1) :
    ‖shortTrace K d (window Q L) (fun x => q x)‖^2 ≤
      16 * (returnCost s Q q)^2 / (L:ℝ)^3 := by
  have ht := (mul_le_mul_of_nonneg_left (short_real hd he K q (window Q L))
    (by positivity : 0 ≤ (L:ℝ) * Real.sqrt L)).trans (h.short_total hk hf hl le_rfl)
  have hh := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh]

def traceBill (s : X → Site L) (Q : ℕ) (q : X → ℝ) :=
  2 * (traceCost Q L * budget s (fun x => q x)) + 32 * (returnCost s Q q)^2 / (L:ℝ)^3

theorem Compare.constant (h : Compare K s b Q) (hk : Markov K) (hf : Lift K q p L)
    (hl : 2 ≤ L) (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) :
    ((∑ x, q x * (R x x - 1)) - principal X d * (∑ x, q x))^2 ≤ traceBill s Q q := by
  let t := fun x => (q x:ℂ)
  have ht : testTrace (R-1) t - principal X d * (∑ x, t x) =
      longError K R d Q L t + shortTrace K d (window Q L) t := by
    rw [longError,sub_add_cancel]
  have hh := norm_add_two (longError K R d Q L t) (shortTrace K d (window Q L) t)
  rw [← ht] at hh
  simp only [testTrace,Matrix.sub_apply,Matrix.one_apply_eq,t,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  refine hh.trans ?_
  unfold traceBill
  exact add_le_add (mul_le_mul_of_nonneg_left (h.long_bound hk hr hd he (fun x => q x)) zero_le_two)
    ((mul_le_mul_of_nonneg_left (h.short_bound hk hf hl hd he) zero_le_two).trans_eq (by ring))

end Sweep.Chain
