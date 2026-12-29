module

public import Sweep.FoldCost

/-! # Controlling the two energies even when the geometric comparison fails -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


variable {q : α → ℝ}

theorem arc_ceiling (f : Perm α) (P : Finset α) (hq : ∀ x, |q x| ≤ 1) :
    arcPower f P q ≤ (Fintype.card α:ℝ)^4 := by
  let N := Fintype.card α
  have he (B : Finset α) : |flow q B| ≤ (N:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hq x)).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_univ _)
  rw [shard_sum]
  refine (sum_le_sum (s := P) fun x _ =>
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (he (shard f P x)) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ P))
    (sq_nonneg _)).trans ?_
  rw [← pow_succ']
  exact_mod_cast (show N^3 ≤ N^4 by cases N with
    | zero => decide
    | succ n => exact Nat.pow_le_pow_right (by omega) (by decide))

theorem self_ceiling (f : Perm α) (hq : ∀ x, |q x| ≤ 1) :
    self q f ≤ (Fintype.card α:ℝ)^4 := by
  have hr := rough_self f hq
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul] at hr
  refine (le_of_sq_le_sq hr (sq_nonneg _)).trans ?_
  have h (n : ℕ) : n^2 ≤ n^4 := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  exact_mod_cast h (Fintype.card α)

theorem marked_loss (D : Switches ι α) (S : Spray α) (hs : Covers D S)
    (hq : ∀ x, |q x| ≤ 1) (b : Option Bool) :
    |multiplier b*(fair ι).law.eval (fun c => self q (D.run c)) - marked D S q b| ≤
      3*(Fintype.card α:ℝ)^4 := by
  let N := (Fintype.card α:ℝ)^4
  have h₀ : 0 ≤ (fair ι).law.eval (fun c => self q (D.run c)) :=
    Weighted.eval_nonneg _ fun _ _ => self_nonneg _ _
  have h₁ : (fair ι).law.eval (fun c => self q (D.run c)) ≤ N :=
    Weighted.eval_upper _ (fair _).total fun c _ => self_ceiling _ hq
  have h₂ : 0 ≤ probesMean D S q := Weighted.eval_nonneg _ fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ missedPower D S q := Weighted.eval_nonneg _ fun _ _ =>
    sum_nonneg fun _ _ => cost_nonneg _ _
  have ht : (blend ι S).total = 1 := Weighted.paired_total _ (Coins.total _) (total _)
  have h₄ : probesMean D S q ≤ N := Weighted.eval_upper _ ht fun _ _ => arc_ceiling _ _ hq
  have h₅ : missedPower D S q ≤ N := by
    refine Weighted.eval_upper _ ht fun a _ => le_trans ?_ (self_ceiling (D.run a.1) hq)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => cost_nonneg _ _
  have hr : renewal D S q = probesMean D S q + 2*missedPower D S q := by
    rw [renewal_eq D S hs q,Weighted.eval_add,Weighted.eval_mul]; rfl
  change _ ≤ 3*N
  rcases b with _ | b
  · have hn : 0 ≤ N := by unfold N; positivity
    have hc : 0 ≤ currentSquare D S q := Weighted.eval_nonneg _ fun _ _ => sq_nonneg _
    simp only [multiplier,marked,zero_mul,zero_sub,abs_neg,abs_of_nonneg hc]
    refine le_trans (b:=N) ?_ (by linarith only [hn])
    refine Weighted.eval_upper _ ht fun a _ => ?_
    have hh : |flow q (kept D a)| ≤ Fintype.card α := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hq x)).trans ?_)
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_univ _)
    refine (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_)
    unfold N
    exact_mod_cast (show Fintype.card α ^ 2 ≤ Fintype.card α ^ 4 by
      generalize Fintype.card α = k
      cases k with
      | zero => decide
      | succ k => exact Nat.pow_le_pow_right (by omega) (by decide))
  cases b <;> simp only [multiplier,marked,hr,abs_le] <;>
    constructor <;> linarith


end Window

end Mott.Wind.Resolvent
