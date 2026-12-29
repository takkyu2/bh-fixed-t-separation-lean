module

public import Sweep.CoilMain

/-! # A uniform bound linear in the full vector current norm -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

def coilBill (Q D N : ℕ) :=
  2 * traceCost Q 1 + 2 * coilPrice Q D N ^ 2 * Q * (1+3*travelFactor Q)

theorem coilBill_pos (Q D N : ℕ) : 0 ≤ coilBill Q D N := by
  have := travel_pos Q
  unfold coilBill traceCost
  positivity

omit [DecidableEq X] in
theorem Cubic.axis_budget (hs : Cubic K s q₃) (hk : Markov K) (i : Axis) :
    budget s (fun x => q₃ i x) ≤ (Fintype.card X:ℝ) + vectorCost s q₃ :=
  ((hs.2 i).budget_bound hk s).trans (add_le_add le_rfl
    (single_le_sum (f := fun t => normCost s (q₃ t)) (fun _ _ => norm_pos _ _) (mem_univ i)))

omit [DecidableEq X] in
theorem Cubic.upper_journey (hs : Cubic K s q₃) (hk : Markov K) (Q : ℕ) :
    Chain.journey s q₃ Q ≤ (1+3*travelFactor Q) * (Fintype.card X + vectorCost s q₃) := by
  have hh := vector_nonneg s q₃
  linarith only [hs.journey hk Q,hh,mul_nonneg (travel_pos Q) hh]

theorem Compare.constant_linear (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (i : Axis)
    (hr : Renew d K M) (ha : 1/2 ≤ d) (he : d < 1) :
    ((∑ x, q₃ i x * (M x x - 1)) - principal X d * (∑ x, q₃ i x))^2 ≤
      coilBill Q D N * (Fintype.card X + vectorCost s q₃) := by
  let t := fun x => (q₃ i x:ℂ)
  have ht : testTrace (M-1) t - principal X d * (∑ x, t x) =
      longError K M d Q L t + shortTrace K d (window Q L) t := by
    rw [longError,sub_add_cancel]
  have hh := norm_add_two (longError K M d Q L t) (shortTrace K d (window Q L) t)
  rw [← ht] at hh
  simp only [testTrace,Matrix.sub_apply,Matrix.one_apply_eq,t,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  have hb := (hc.winding_square hk hs hd hn hl i ha he).trans
    (mul_le_mul_of_nonneg_left (hs.upper_journey hk Q) (by positivity))
  have hu : traceCost Q L ≤ traceCost Q 1 := by
    unfold traceCost
    rw [Nat.cast_one,div_one]
    exact div_le_self (by positivity) (by exact_mod_cast NeZero.one_le)
  have hv := (hc.long_bound hk hr ha he (fun x => q₃ i x)).trans
    (mul_le_mul hu (hs.axis_budget hk i) (budget_pos _ _) (by unfold traceCost; positivity))
  unfold coilBill
  linarith only [hh,hb,hv]

end Sweep.Chain
