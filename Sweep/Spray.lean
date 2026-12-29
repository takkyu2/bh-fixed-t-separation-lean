module

public import Mott.Current

/-! # Independent probes on a finite set, allowing forced and forbidden sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

structure Spray (α : Type) where
  p : α → ℝ
  bounds : ∀ x, p x ∈ Set.Icc (0:ℝ) 1

namespace Spray
variable (D : Spray α)

def coin (x : α) (b : Bool) : ℝ := if b then D.p x else 1-D.p x

omit [Fintype α] [DecidableEq α] in
theorem pos (x : α) (b : Bool) : 0 ≤ D.coin x b := by
  cases b
  · exact sub_nonneg.mpr (D.bounds x).2
  · exact (D.bounds x).1

def law : Weighted (Toss α) where
  dom := univ
  w y := ∏ i, D.coin i (y i)
  nonneg _ _ := prod_nonneg fun i _ => D.pos i _

@[simp] theorem total : D.law.total = 1 := by
  change (∑ y : Toss α, ∏ i, D.coin i (y i)) = 1
  rw [← Fintype.prod_sum D.coin]
  exact prod_eq_one fun i _ => by simp [coin]

def setBit (x : α) (b : Bool) (y : Toss α) : Toss α := Function.update y x b

def invert (x : α) : Perm (Toss α) where
  toFun y := setBit x (!(y x)) y
  invFun y := setBit x (!(y x)) y
  left_inv y := by simp [setBit]
  right_inv y := by simp [setBit]

def both (x : α) (F : Toss α → ℝ) (y : Toss α) :=
  D.p x * F (setBit x true y) + (1-D.p x) * F (setBit x false y)

theorem resample (x : α) (F : Toss α → ℝ) :
    D.law.eval (D.both x F) = D.law.eval F := by
  suffices D.law.eval (fun y => D.both x F y - F y) = 0 by
    rwa [Weighted.eval_sub,sub_eq_zero] at this
  let G (y : Toss α) := D.law.w y * (D.both x F y - F y)
  change ∑ y, G y = 0
  have he : ∑ y, G (invert x y) = ∑ y, G y := Equiv.sum_comp (invert x) G
  have ha (y : Toss α) : G (invert x y) = -G y := by
    let z := invert x y
    have hw : ∏ i ∈ univ.erase x, D.coin i (z i) = ∏ i ∈ univ.erase x, D.coin i (y i) := by
      refine prod_congr rfl fun i hi => ?_
      have hi := (mem_erase.mp hi).1
      simp [z,invert,setBit,hi]
    have h (w : Toss α) : D.law.w w =
        (∏ i ∈ univ.erase x, D.coin i (w i)) * D.coin x (w x) :=
      (prod_erase_mul _ _ (mem_univ x)).symm
    change G z = -G y
    unfold G
    rw [h z,h y,hw]
    have hz : z = setBit x (!(y x)) y := rfl
    have hy : setBit x (y x) y = y := by simp [setBit]
    cases hb : y x <;> rw [hb] at hy hz <;>
      simp only [both,coin,hz,Bool.not_true,Bool.not_false,setBit,Function.update_self,
        Function.update_idem,ite_true,Bool.false_eq_true,ite_false] <;>
      unfold setBit at hy <;> rw [hy] <;> ring
  simp only [ha,sum_neg_distrib] at he
  linarith

end Spray
end Mott
