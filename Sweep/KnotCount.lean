module

public import Sweep.ChordFlow

/-! # Number of excluded marked slots on normal samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable {u t D : ℕ}

variable (x : Scene τ L K n m d)

variable {i : Axis}


def removed := #(active x) - #(P.bulk x)

theorem removed_bound (hx : P.regular x) :
    (P.removed x:ℝ) ≤ P.A.Q * ∑ o : Site L, flag (P.debris (o,x)) := by
  let D := active x \ P.bulk x
  have he : P.removed x = #D := (card_sdiff_of_subset (P.bulk_subset x)).symm
  have hs : (#D:ℝ) = ∑ z ∈ D, (1:ℝ) := by simp
  rw [he,hs,← sum_fiberwise D x.book.floorSite,mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  by_cases hh : P.debris (o,x)
  · rw [flag_one hh,mul_one]
    refine Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ (subset_univ D))).trans ?_)
    exact (count_site x.book.floorSite o).symm.trans_le (P.count (o,x) hx)
  rw [flag_zero hh,mul_zero]
  have hn : D.filter (fun z => x.book.floorSite z = o) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,ho⟩ := mem_filter.mp hz
    exact hh ⟨z,ho,mem_sdiff.mp hz⟩
  rw [hn,card_empty,Nat.cast_zero]

def excess := if P.regular x then (P.removed x:ℝ) else 0

theorem excess_mass (hp : P.paid n) :
    (P.law n).eval (fun x => P.excess x / (L:ℝ)^3) ≤ P.A.Q * (2/(L:ℝ)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.debris_simple hp) (by positivity))
  rw [Weighted.event_flag,P.mean,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun y _ => ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [excess]
  split
  · rename_i h
    exact P.removed_bound y h
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => flag_nonneg _)

end Mott.Scene.Trial
