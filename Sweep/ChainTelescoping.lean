module

public import Sweep.ChainReturn

/-! # Summing three-dimensional return probabilities without a logarithmic loss -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable {q : X → ℝ} {F G : ℝ → ℝ}

def drop (n : ℕ) := 1 / Real.sqrt n

theorem drop_pos (n : ℕ) : 0 ≤ drop n := by unfold drop; positivity

theorem drop_mono (hn : 1 ≤ n) (hm : n ≤ m) : drop m ≤ drop n := by
  unfold drop
  gcongr

theorem drop_step (hn : 1 ≤ n) :
    1 ≤ 2 * Real.sqrt (n+1:ℝ)^3 * (drop n - drop (n+1)) := by
  rw [drop,drop,Nat.cast_succ]
  let x := Real.sqrt n
  let y := Real.sqrt (n+1:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have he : y^2 - x^2 = 1 := by
    unfold x y
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  change 1 ≤ 2 * y^3 * (1/x - 1/y)
  field_simp
  have hu : (y-x)*(x+y) = 1 := by linarith only [he]
  have hv := mul_le_mul_of_nonneg_left (add_le_add hxy (le_refl y)) (sub_nonneg.mpr hxy)
  linarith only [hxy,congrArg (y * ·) hu,mul_le_mul_of_nonneg_left hv hy.le]

theorem drop_start (hl : 2 ≤ L) : Real.sqrt L * drop (L-1) ≤ 2 := by
  have hh : 0 < L-1 := by omega
  rw [drop,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast (show L ≤ 4*(L-1) by omega)

end Sweep.Chain
