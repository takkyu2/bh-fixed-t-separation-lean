module

public import Sweep.ProductSteps
public import Sweep.PairSector

/-! # Drop only the nonnegative mutual collision energy between the marked cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}


theorem together (u : S → ℕ) (a b : Config S k) :
    price u a + price u b ≤ price u (bundle S finSumFinEquiv (a,b)) := by
  unfold price potential
  simp only [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [add_counts,Nat.cast_add]
  nlinarith only [show 0 ≤ (number (occupation a) z:ℝ) * number (occupation b) z by positivity]

theorem tag_pair (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (k : ℕ) (u : S → ℕ) :
    PairUpper (bundle S finSumFinEquiv) (tag k B t u) (tag (k+k) B t u) := by
  have hp (j : ℕ) (a b : Config S j) : 0 ≤ parallelStep j B t a b :=
    prod_nonneg (s := univ) fun i _ => leg_nonneg hb ht (a i) (b i)
  have hh (j : ℕ) (a b : Config S j) : 0 ≤ tag j B t u a b :=
    mul_nonneg (Real.exp_pos _).le (hp _ _ _)
  refine ⟨hh k,hh _,fun a b c d => ?_⟩
  simp only [tag,of_apply,split_hop]
  rw [mul_mul_mul_comm (Real.exp _) _ (Real.exp _),← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (together _ _ _) (neg_nonpos.mpr ht)))
    (mul_nonneg (hp _ _ _) (hp _ _ _))

theorem twinned_le [NeZero K] (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (k : ℕ)
    (A : Finset (Film S K n m)) :
    twinned k B t A ≤ (tagged k B t A)^2 := by
  have hu := PairUpper.run (loads A) (fun p => PairUpper.run p (tag_pair hb ht k))
  exact hu.close (pair_turn (S := S) (k := k))

end Mott.Tags

