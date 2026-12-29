module

public import Sweep.LaceLeading
public import Sweep.LaceBlend

/-! # The remaining length collisions are bounded by one exceptional long interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}

variable {p : PairSettings} {L Q m : ℕ}
open Sweep.Chain

open Spray
variable (S H T₀ : Spray α) {r η κ : ℝ}


theorem interval_mass (ho : ordinary f P n) (hd : 0 ≤ δ) (hl : ∀ i, l i ≤ δ)
    (x : α) (hx : x ∈ P) : arc f P l x ≤ n*δ := by
  have ht := next_mem f.symm hx
  have he := (next_arrival f ht).unique (next_arrival f.symm hx).flip
  have hh := shard_flow f ht l
  rw [he] at hh
  rw [hh,flow]
  refine (sum_le_sum (fun i _ => hl _)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho _ ht)) hd

theorem crude_power (f : Perm α) (P : Finset α) (hq : ∀ i, |q i| ≤ 1) :
    arcPower f P q ≤ (Fintype.card α:ℝ)^3 := by
  have ht (x : α) : arc f P q x^2 ≤ (Fintype.card α:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (crude_arc _ _ hq _) _
  refine (sum_le_sum (fun i (_ : i ∈ P) => ht i)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (sq_nonneg _)

theorem length_loss (hl : ∀ i, 0 ≤ l i) (hm : flow l univ ≤ 1)
    (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ) (hq : ∀ i, |q i| ≤ 1)
    (f : Perm α) (P : Finset α) (n d : ℕ) :
    |independent f P l q d - leading f P l q d| ≤
      2*flow q (mesh f P)^2 + correction d *
        (n*δ*arcPower f P q + (Fintype.card α:ℝ)^3 * flag (¬ordinary f P n)) := by
  by_cases ho : ordinary f P n
  · rw [flag_zero (not_not.mpr ho),mul_zero,add_zero,← mul_assoc]
    exact independent_gap hl hm (interval_mass ho hd hl') (by positivity) q d
  have hu (x : α) (hx : x ∈ P) : arc f P l x ≤ 1 := by
    have hh := single_le_sum (f := arc f P l) (fun _ _ => receipt_pos hl _ _ _) hx
    rw [sum_arcs] at hh
    exact hh.trans (flow_unit hl hm _).2
  rw [flag_one ho,mul_one]
  refine (independent_gap hl hm hu zero_le_one q d).trans ?_
  rw [mul_one]
  have ht : 0 ≤ arcPower f P q := sum_nonneg fun i _ => sq_nonneg _
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le (by positivity) (crude_power f P hq)) (correction_nn _))

def led (l q : α → ℝ) (d : ℕ) :=
  (blend ι S).eval fun a => leading (D.run a.1) (marks a.2) l q d

def independentMean (l q : α → ℝ) (d : ℕ) :=
  (blend ι S).eval fun a => independent (D.run a.1) (marks a.2) l q d

theorem avg_length_loss (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : ∀ i, 0 ≤ l i) (hm : flow l univ ≤ 1)
    (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ) (hq : ∀ i, |q i| ≤ 1) (n d : ℕ) :
    |independentMean D S l q d - led D S l q d| ≤
      2*currentSquare D S q + correction d *
        (n*δ*probesMean D S q + (Fintype.card α:ℝ)^5 * Real.exp (-r*n)) := by
  have hh : (blend ι S).eval (fun a => flag (¬ordinary (D.run a.1) (marks a.2) n)) ≤
      (Fintype.card α:ℝ)^2*Real.exp (-r*n) := by
    rw [blend,Weighted.paired_eval]
    exact (fair ι).law.eval_upper (fair ι).total fun c _ => long_interval S hr hp hu (D.run c) n
  rw [independentMean,led,← Weighted.eval_sub]
  refine ((blend ι S).abs_eval _).trans (((blend ι S).eval_mono (fun a _ =>
    length_loss hl hm hd hl' hq (D.run a.1) (marks a.2) n d)).trans ?_)
  simp only [Weighted.eval_add,Weighted.eval_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (correction_nn _))
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (Fintype.card α:ℝ)^3 by positivity)).trans_eq
    (by ring)

end Mott.Wind.Resolvent.Lace
