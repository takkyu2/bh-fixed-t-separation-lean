module

public import Sweep.RidgeSlot

/-! # Counting all cyclic translates including those crossing the distinguished vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {P : Matrix X X ℝ} {l h k : ℕ} {F G : X → X → X → ℝ}

theorem cyclic_sum (B : ℕ → ℝ) (n h : ℕ) :
    (∑ j ∈ range n, (B (j+h) - B j)) + (∑ j ∈ range h, (B j - B (n+j))) = 0 := by
  have ht := sum_range_add B n h
  have hu := sum_range_add B h n
  simp_rw [add_comm h] at hu
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith only [ht,hu]

theorem cover_average {a r : ℝ} {B F : ℕ → ℝ} (hh : 1 ≤ h) (hn : h ≤ n)
    (hr : 0 ≤ r) (hb : B 0 = B n) (hf : F 0 = 0)
    (he : ∀ j l, j+l ≤ n → l ≤ h →
      |(l:ℝ)*a - (B (j+l)-B j)| ≤ r + F j) :
    (n:ℝ)*h*|a| ≤ 2*n*r + ∑ j ∈ range n, F j := by
  let m := n+1-h
  have h₁ (j : ℕ) (hj : j ∈ range m) :
      |(h:ℝ)*a - (B (j+h)-B j)| ≤ r + F j :=
    he j h (by have := mem_range.mp hj; unfold m at this; omega) le_rfl
  have h₂ (j : ℕ) (hj : j ∈ range (h-1)) :
      |(h:ℝ)*a - (B (j+1)-B (m+j))| ≤ r + (r + F (m+j)) := by
    have hj' := mem_range.mp hj
    have hl := he 0 (j+1) (by omega) (by omega)
    have hu := he (m+j) (n-(m+j)) (by unfold m; omega) (by unfold m; omega)
    rw [hf,add_zero,zero_add,hb] at hl
    rw [Nat.add_sub_of_le (show m+j ≤ n by unfold m; omega)] at hu
    refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add hl hu))
    apply le_of_eq
    congr 1
    have ht : ((h:ℕ):ℝ) = ((j+1:ℕ):ℝ) + ((n-(m+j):ℕ):ℝ) := by
      exact_mod_cast (show h = j+1+(n-(m+j)) by unfold m; omega)
    rw [ht]
    ring
  have hu := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h₁)
  have hv := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h₂)
  have ht := (abs_add_le _ _).trans (add_le_add hu hv)
  have hw := cyclic_sum B m h
  have hk := sum_range_succ' B (h-1)
  have hl := sum_range_succ (fun j => B (m+j)) (h-1)
  rw [Nat.sub_add_cancel hh] at hk hl
  rw [sum_sub_distrib (s := range h),hk,hl,show m+(h-1) = n by unfold m; omega,hb] at hw
  have hx : (m:ℝ) + ((h-1:ℕ):ℝ) = n := by exact_mod_cast (show m+(h-1) = n by unfold m; omega)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,sum_add_distrib] at ht hw
  have hj := sum_range_add F m (h-1)
  rw [show m+(h-1) = n by unfold m; omega] at hj
  rw [← abs_of_nonneg (show 0 ≤ (n:ℝ)*h by positivity),← abs_mul]
  refine le_trans (le_of_eq ?_) (ht.trans ?_)
  · congr 1
    have hc := congrArg (fun w : ℝ => w*h*a) hx
    linarith only [hw,hc]
  have hc := congrArg (fun w : ℝ => w*r) hx
  linarith only [hj,hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hr]

end Sweep.Chain
