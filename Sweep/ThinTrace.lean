module

public import Sweep.CoilBill

/-! # A volume saving after integrating the square of the current norm -/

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

def thinTrace (Q D N : ℕ) :=
  2 * traceCost Q 1 + 2 * (coilPrice Q D N * (1+3*travelFactor Q))^2

theorem thinTrace_pos (Q D N : ℕ) : 0 ≤ thinTrace Q D N := by
  unfold thinTrace traceCost; positivity

theorem Compare.thin_trace (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hn : window Q L ≤ 2^N) (hl : spanFactor N ≤ L) (i : Axis)
    (hr : Renew d K M) (ha : 1/2 ≤ d) (he : d < 1) :
    (L:ℝ)^4 * ((∑ x, q₃ i x * (M x x - 1)) - principal X d * (∑ x, q₃ i x))^2 ≤
      thinTrace Q D N * ((L:ℝ)^3 + Fintype.card X + vectorCost s q₃)^2 := by
  let t := fun x => (q₃ i x:ℂ)
  have ht : testTrace (M-1) t - principal X d * (∑ x, t x) =
      longError K M d Q L t + shortTrace K d (window Q L) t := by
    rw [longError,sub_add_cancel]
  have hh := norm_add_two (longError K M d Q L t) (shortTrace K d (window Q L) t)
  rw [← ht] at hh
  simp only [testTrace,Matrix.sub_apply,Matrix.one_apply_eq,t,← Complex.ofReal_mul,
    ← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  let Z := (Fintype.card X:ℝ) + vectorCost s q₃
  have hz := add_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card X)) (vector_nonneg s q₃)
  have hp := coilPrice_pos Q D N
  have hu := travel_pos Q
  have hv : (L:ℝ)^2 * ‖shortTrace K d (window Q L) t‖ ≤
      coilPrice Q D N * (1+3*travelFactor Q) * ((L:ℝ)^3 + Z) := by
    refine (mul_le_mul_of_nonneg_left (short_real ha he K (q₃ i) _) (sq_nonneg _)).trans ?_
    refine (hc.winding_sum hk hs hd hn hl i).1.trans ?_
    rw [mul_assoc (coilPrice _ _ _) (1+_)]
    exact mul_le_mul_of_nonneg_left ((hs.upper_journey hk Q).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))) hp
  have hb := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,← pow_mul,mul_pow _ ((L:ℝ)^3 + Z)] at hb
  have hm : (L:ℝ)^4 * ‖longError K M d Q L t‖ ^ 2 ≤
      traceCost Q 1 * ((L:ℝ)^3 + Z)^2 := by
    refine (mul_le_mul_of_nonneg_left ((hc.long_bound hk hr ha he t).trans
      (mul_le_mul_of_nonneg_left (hs.axis_budget hk i) (by unfold traceCost; positivity)))
        (by positivity : 0 ≤ (L:ℝ)^4)).trans ?_
    have hh : (L:ℝ)^4 * (traceCost Q L * Z) = traceCost Q 1 * ((L:ℝ)^3 * Z) := by
      have := side_pos L
      unfold traceCost
      rw [Nat.cast_one,div_one]
      field_simp
    rw [hh]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold traceCost; positivity)
    rw [sq ((L:ℝ)^3 + Z)]
    exact mul_le_mul (le_add_of_nonneg_right hz) (le_add_of_nonneg_left (by positivity)) hz
      (add_nonneg (by positivity) hz)
  rw [add_assoc ((L:ℝ)^3)]
  unfold thinTrace
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (L:ℝ)^4)).trans ?_
  dsimp only [t,Z] at hm hb
  rw [show (2:ℕ)*2=4 by rfl] at hb
  linarith only [hm,hb]

end Sweep.Chain
