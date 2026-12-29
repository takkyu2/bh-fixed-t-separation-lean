module

public import Sweep.OffDiagonal
public import Mott.Retained

/-! # A uniform exponential occupation estimate at a fixed site -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {p n m K k N : ℕ}
  {B : Matrix S S ℝ} {t h w β ε : ℝ}
  [NeZero K] {G : Vicinity S}


theorem initial_le (z : Film S K n m) (x : S) :
    (initial z x:ℝ) ≤ 1 + (excess z:ℝ) + (support z).card := by
  let f := fun y => (initial z y:ℝ) + flag ((0,y) ∈ support z) - 1
  have hp (y) : 0 ≤ f y := by
    unfold f
    by_cases hy : (0,y) ∈ support z
    · rw [flag_one hy,add_sub_cancel_right]; positivity
    rw [flag_zero hy,initial,beginTape,input,vacant_row hy,idle_count]; simp
  have ht := single_le_sum (fun y _ => hp y) (mem_univ x)
  have hh : (∑ y, flag ((0,y) ∈ support z)) ≤ ((support z).card:ℝ) := by
    rw [Atlas.flag_count]
    exact Nat.cast_le.mpr (card_le_card_of_injOn (fun y => (0,y))
      (fun y hy => (mem_filter.mp hy).2) (fun _ _ _ _ h => congrArg Prod.snd h))
  simp only [f,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  rw [excess]
  push_cast
  linarith only [ht,hh,flag_nonneg ((0,x) ∈ support z)]

variable (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
include H hh

theorem exponential_hits (x : S) :
    let F := catalog G K n m
    ∑ z ∈ F.hits univ (0,x), closedW B h t z * Real.exp (initial z x) ≤ Real.exp 1 := by
  intro F
  let b := elapsed n m t
  have hb : 512 ≤ b := H.beta
  have hp : 0 < b := by linarith
  have hg : |h+1/b| ≤ 3/8 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hh
    have he : 1/b ≤ 1/512 := one_div_le_one_div_of_le (by norm_num) hb
    rw [abs_le]
    constructor <;> linarith [show (0:ℝ) < 1/b by positivity]
  have hw := F.light_hits H.hood (H.small _ hg) univ (0,x)
  refine le_trans ?_ (mul_le_of_le_one_right (Real.exp_pos 1).le (hw.trans (by norm_num)))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have he : elapsed n m t * (h+1/b-h) = 1 := by
    change b * _ = _
    field_simp
    ring
  rw [Catalogue.reserve,closed_shift B h (h+1/b),he,one_mul,mul_assoc,mul_left_comm (Real.exp 1),
    ← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg h z)
  change (initial z x:ℝ) ≤ 1 + ((excess z:ℝ) + 2 * (support z).card)
  linarith only [initial_le z x,Nat.cast_nonneg (α := ℝ) (support z).card]

end Mott.Tags
