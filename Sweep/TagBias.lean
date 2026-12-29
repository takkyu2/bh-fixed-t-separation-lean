module

public import Sweep.TagSlant

/-! # Paying the price of a first exit in any of the tagged coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

def inside (x : Site L) (d : ℕ) (a : Config (Site L) k) :=
  ∀ i, separation x (a i) ≤ d

def extent (x : Site L) (a : Config (Site L) k) :=
  Real.exp (∑ i, (separation x (a i) : ℝ))

def bias (x : Site L) (a : Config (Site L) k) :=
  slant x (fun i => -(i.val:ℝ)) a

theorem outside (hx : ¬ inside x d a) : Real.exp d ≤ extent x a := by
  unfold inside at hx
  push Not at hx
  obtain ⟨i,hi⟩ := hx
  apply Real.exp_le_exp.mpr
  exact le_trans (by exact_mod_cast hi.le : (d:ℝ) ≤ separation x (a i))
    (single_le_sum (f := fun j => (separation x (a j) : ℝ)) (fun _ _ => by positivity) (mem_univ i))

theorem bias_extent (x : Site L) (a : Config (Site L) k) :
    bias x a * extent x a = slant x (fun i => 1-(i.val:ℝ)) a := by
  rw [bias,extent,slant,slant,← Real.exp_add,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem bias_turn (x : Site L) (a : Config (Site L) (k+1)) (ha : a 0 = x) :
    bias x (turn _ _ a) = bias x a * extent x a := by
  rw [bias_extent,bias,slant,slant,Fin.sum_univ_castSucc,Fin.sum_univ_succ (n := k)
    (f := fun i => (1 - (i.val:ℝ)) * (separation x (a i) : ℝ))]
  simp only [turn_at,rotate_mid,finRotate_last,ha,sep_self,Nat.cast_zero,mul_zero,
    zero_add,add_zero,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  congr 1
  exact sum_congr rfl fun i _ => by ring

def narrow (k : ℕ) (x : Site L) (d : ℕ) (r t : ℝ) (u : Site L → ℕ) :=
  trim (inside x d) (tag k (cubicRates L r) t u)

theorem step_paid (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) (d k : ℕ) (u : Site L → ℕ) :
    Transfer (bias x) (extent x) (Real.exp d) (tag k (cubicRates L r) t u)
      (narrow k x d r t u) (parallelStep k (cubicRates L (Real.exp k * r)) t) := by
  refine one_step (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun _ => outside) ?_ ?_ ?_ ?_
  · intro a b
    rw [tag,of_apply,parallelStep,of_apply]
    exact mul_nonneg (Real.exp_pos _).le
      (prod_nonneg fun i _ => leg_nonneg (rates_nn hr) ht (a i) (b i))
  · intro a b
    rw [parallelStep,of_apply]
    exact prod_nonneg fun i _ => leg_nonneg (rates_nn (mul_nonneg (Real.exp_pos _).le hr)) ht (a i) (b i)
  · apply tag_slant hr ht x
    intro i
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast i.isLt.le
  intro a b
  rw [bias_extent,bias_extent]
  refine tag_slant hr ht x ?_ _ _ _
  intro i
  have h : (i.val:ℝ) < k := by exact_mod_cast i.isLt
  have h' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt))
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

end Mott.Tags

