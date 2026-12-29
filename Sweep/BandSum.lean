module

public import Sweep.BandParams

/-! # A positive linear functional on local spectral costs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch Tags
open Wind.Scale Spray
variable {L a j : ℕ} [NeZero L] {η r R : ℝ}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {D : Switches ι X}
namespace Bands
variable {A : Bands} {F : ℕ} {Y : Type}


def gather (j : ℕ) (f : Axis → Site L → ℝ) :=
  ∑ i, #(ball (0:Site L) j) * ∑ o ∈ ball 0 j, (j:ℝ)^2 * f i o

theorem gather_mono {f g : Axis → Site L → ℝ}
    (h : ∀ i, ∀ o ∈ ball (0:Site L) j, f i o ≤ g i o) :
    gather j f ≤ gather j g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun o ho =>
    mul_le_mul_of_nonneg_left (h i o ho) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem gather_pos {f : Axis → Site L → ℝ} (h : ∀ i o, 0 ≤ f i o) (j : ℕ) :
    0 ≤ gather j f := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (h _ _))

theorem gather_eval (W : Weighted Y) (f : Y → Axis → Site L → ℝ) (j : ℕ) :
    W.eval (fun z => gather j (f z)) = gather j fun i o => W.eval fun z => f z i o := by
  simp only [gather,Weighted.eval_sum,Weighted.eval_mul]

theorem gather_bound {f : Axis → Site L → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hj : width j ≤ L) (h : ∀ i o, f i o ≤ b) :
    gather j f ≤ 3 * diffFactor j * b := by
  have hn : (#(ball (0:Site L) j):ℝ) ≤ (width j:ℝ)^3 := by
    have hi : #(ball (0:Site L) j) ≤ width j^3 := by
      simpa only [Patch.sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
        using ball_count hj (0:Site L) 0
    exact_mod_cast hi
  refine (gather_mono (j := j) (g := fun _ _ => b) (fun i o _ => h i o)).trans ?_
  simp only [gather,sum_const,nsmul_eq_mul,card_univ,Axis,Fintype.card_fin]
  rw [Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hn
    (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity) (by positivity))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold diffFactor
  ring

theorem gather_diff (R : ℝ) (j : ℕ) (f : Axis → Site L → Site L → ℝ) :
    diffPrice R j f ≤ gather j (fun i o => bandPower R (f i o)) :=
  sum_le_sum fun i _ => difference_cost R j (f i)

end Bands

end Mott.Spatial
