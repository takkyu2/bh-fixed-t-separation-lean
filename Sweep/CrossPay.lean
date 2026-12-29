module

public import Sweep.CrossMean

/-! # Separating deterministic costs from the two random fourth moments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}


theorem pair_payment (a b w e d u κ : ℝ) (hk : 0 < κ)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hu : u ≤ d) :
    u * (2*κ*(a+4*b+4*u)+(w+d*e)) ≤
      (κ*a^2 + w^2/κ) + (4*κ)*b^2 + (14*κ)*u^2 + d^2*e := by
  have hh : w*u ≤ w^2/κ + κ*u^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hk]
    linarith only [sq_nonneg (w-κ*u),sq_nonneg w,sq_nonneg (κ*u)]
  linarith only [hh,mul_le_mul_of_nonneg_right hu (mul_nonneg hd he),
    mul_nonneg hk.le (sq_nonneg (a-u)),mul_nonneg hk.le (sq_nonneg (b-u))]

def straightCost (α : Type) [Fintype α] (L Q m : ℕ) (R κ : ℝ) :=
  κ * openPrice α L Q m R ^ 2 + (Fintype.card α * (48019 * (m:ℝ)))^2 / κ

omit [Fintype ι] [NeZero L] in
theorem pay_all (G : TestSet α) (hg : G.cap) (s : α → Site L) (Q m F : ℕ)
    (R : ℝ) (hk : 0 < κ) (P : Finset α) (c : Toss ι) :
    crossCost D G s Q m F R κ P c ≤
      straightCost α L Q m R κ + (4*κ)*G.mass (mesh (D.run c) P)^2 +
        (14*κ)*G.weigh (arcPower (D.run c) P)^2 +
        gross α ^ 2 * flag (¬ openings D s Q m F P c) := by
  have hh := gross_bound G hg (D.run c) P
  refine le_trans ?_ (pair_payment _ _ _ _ _ _ _ hk (flag_nonneg _) (by unfold gross; positivity) hh)
  rw [G.arc_score, sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)) le_rfl) (G.score_pos _ _ _)
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := G.score (D.run c) P)
    (fun _ _ => G.score_pos _ _ _) hx) (by norm_num)

end Mott.Wind.Resolvent
