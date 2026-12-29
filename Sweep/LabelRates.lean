module

public import Sweep.SplitKernel
public import Mott.Rates
public import Mott.RowBound

/-! # Independent hopping coefficients on the fixed set of labels -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {X : Type} [Fintype X] [DecidableEq X] {w : X → ℝ} {b c : ℝ}

def singleHeat (L : ℕ) (c : ℝ) := exp (Mott.cubicRates L c)

theorem single_pos (hc : 0 ≤ c) (a b : Site L) : 0 ≤ singleHeat L c a b :=
  Mott.exp_entry_nonneg (Mott.traffic_nonneg (fun _ => hc)) a b

theorem single_row (hc : 0 ≤ c) (a : Site L) : ∑ y, singleHeat L c a y ≤ Real.exp (6*c) :=
  Mott.rows_exp_of_nonneg (Mott.traffic_nonneg (fun _ => hc)) (Mott.cubicRates_sum hc) a

theorem single_flip (c : ℝ) (a b : Site L) :
    Mott.cubicRates L c a b = Mott.cubicRates L c b a := by
  simp only [Mott.cubicRates,Mott.traffic,Matrix.sum_apply,single_apply]
  let f : Edge L → Edge L := fun ⟨x,i,d⟩ => (x,i,!d)
  let e : Edge L ≃ Edge L :=
    { toFun := f, invFun := f, left_inv := by rintro ⟨x,j,_|_⟩ <;> rfl
      right_inv := by rintro ⟨x,j,_|_⟩ <;> rfl }
  conv_rhs => rw [← e.sum_comp]
  refine sum_congr rfl ?_
  rintro ⟨x,j,_|_⟩ _ <;> simp [e,f,Mott.src,Mott.dst,and_comm]

theorem single_symm (c : ℝ) (a b : Site L) : singleHeat L c a b = singleHeat L c b a := by
  have h : (Mott.cubicRates L c)ᵀ = Mott.cubicRates L c := by
    ext i j; exact single_flip _ _ _
  have he : (singleHeat L c)ᵀ = singleHeat L c := by rw [singleHeat,← Matrix.exp_transpose,h]
  exact congrArg (fun M => M b a) he

def population (x : X → Site L) (a : Site L) : ℝ :=
  ∑ j, if x j = a then (1:ℝ) else 0

def interactions (x : X → Site L) : ℝ :=
  ∑ a, population x a * (population x a - 1) / 2

omit [DecidableEq X] in
theorem population_pos (x : X → Site L) (a : Site L) : 0 ≤ population x a :=
  sum_nonneg fun _ _ => by split <;> norm_num

omit [DecidableEq X] in
theorem population_sum (x : X → Site L) : ∑ a, population x a = Fintype.card X := by
  unfold population
  rw [sum_comm]
  simp

def hit (c : ℝ) (i : X) (x y : X → Site L) : ℝ :=
  if ∀ j, j ≠ i → x j = y j then Mott.cubicRates L c (x i) (y i) else 0

def cloud (L : ℕ) (b : ℝ) (w : X → ℝ) : Matrix (X → Site L) (X → Site L) ℝ :=
  .of fun x y => (∑ i, hit (w i) i x y) - if x = y then b * interactions x else 0

theorem hit_pos (hc : 0 ≤ c) (i : X) (x y : X → Site L) : 0 ≤ hit c i x y := by
  unfold hit; split
  · exact Mott.traffic_nonneg (fun _ => hc) _ _
  exact le_rfl

theorem cloud_off (b : ℝ) (hw : ∀ i, 0 ≤ w i) : PositiveOff (cloud L b w) := by
  intro x y h
  simp only [cloud,of_apply,ite_eq_right h,sub_zero]
  exact sum_nonneg fun i _ => hit_pos (hw i) i x y

theorem cloud_eq (v g : ℝ) (L : ℕ) :
    cloud L (v*g) (fun _ : Label L => v) = -v • H L g := by
  ext x y
  have he : interactions x = pairs x := by
    have hh (a) : population x a = (occ x a : ℝ) := by
      change _ = (Mott.number (Mott.occupation x) a : ℝ)
      simp [population,Mott.number_eq_sum]
    simp only [interactions,pairs,hh]
  have hx (i : Label L) (e : Edge L) :
      (∀ j, j ≠ i → x j = y j) ∧ x i = src e ∧ y i = dst e ↔
        x i = src e ∧ Function.update x i (dst e) = y := by
    constructor
    · rintro ⟨h,h₁,h₂⟩
      refine ⟨h₁,funext fun j => ?_⟩
      by_cases hj : j = i
      · simp [hj,h₂]
      simp [hj,h j hj]
    rintro ⟨h,rfl⟩
    exact ⟨fun _ hj => by simp [hj],h,by simp⟩
  have hh : ∑ i, hit v i x y = v * ∑ e, hop e x y := by
    simp only [hit,Mott.cubicRates,Mott.traffic,Matrix.sum_apply,single_apply,ite_sum_zero]
    rw [sum_comm]
    simp only [hop,of_apply,mul_sum,mul_ite,mul_one,mul_zero]
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    have hh' : (∀ j, j ≠ i → x j = y j) ∧ Mott.src e = x i ∧ Mott.dst e = y i ↔
        x i = src e ∧ Function.update x i (dst e) = y := by
      rw [← hx,eq_comm (a := Mott.src e),eq_comm (a := Mott.dst e)]
      rfl
    simp only [← ite_and,hh']
  simp only [cloud,of_apply,H,Matrix.smul_apply,Matrix.sub_apply,Matrix.sum_apply,
    smul_eq_mul,diagonal_apply,hh,he]
  split <;> ring

end Kernel
end Sweep
