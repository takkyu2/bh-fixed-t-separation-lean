module

public import Mott.Coefficient

/-! # Room for charge, spatial variation and excluded volume in the single-cell estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def tax (D : Finset V) : ℝ := (11/10:ℝ)^D.card

omit [DecidableEq V] in
theorem tax_one (D : Finset V) : 1 ≤ tax D := one_le_pow₀ (by norm_num)

omit [DecidableEq V] in
theorem tax_pos (D : Finset V) : 0 < tax D := zero_lt_one.trans_le (tax_one _)

theorem tax_insert (hx : x ∉ D) : tax (insert x D) = 11/10 * tax D := by
  rw [tax,tax,card_insert_of_notMem hx,pow_succ']

theorem tax_union (S T : Finset V) : tax (S ∪ T) ≤ tax S * tax T := by
  unfold tax
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)

omit [DecidableEq Ω] [Fintype Ω] in
theorem tax_ban (hd : ∀ x, (F.graph.hood x).card ≤ 9) (p : Ω) :
    tax (F.ban p) ≤ Real.exp (F.size p) := by
  have h : (11/10:ℝ) ≤ Real.exp (1/10) := by linarith [Real.add_one_le_exp (1/10)]
  refine (pow_le_pow_left₀ (by norm_num) h (F.ban p).card).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith [F.ban_bound hd p,F.size_nonneg p]

def qcost (q : ℤ) := 1+|(q:ℝ)|

theorem qcost_one (q : ℤ) : 1 ≤ qcost q := le_add_of_nonneg_right (abs_nonneg _)

theorem qcost_pos (q : ℤ) : 0 < qcost q := zero_lt_one.trans_le (qcost_one _)

theorem qcost_sub (q k : ℤ) : qcost (q-k) ≤ qcost q * qcost k := by
  unfold qcost
  rw [Int.cast_sub]
  linarith [abs_sub (q:ℝ) (k:ℝ),mul_nonneg (abs_nonneg (q:ℝ)) (abs_nonneg (k:ℝ))]

def expenses (Q : Ω → ℤ) (p : Ω) : ℝ :=
  tax (F.ban p) * Real.exp (F.size p) * qcost (Q p)

omit [DecidableEq Ω] [Fintype Ω] in
theorem expenses_one (Q : Ω → ℤ) (p : Ω) : 1 ≤ F.expenses Q p :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (tax_one _)
    (Real.one_le_exp_iff.mpr (F.size_nonneg _))) (qcost_one _)

omit [DecidableEq Ω] [Fintype Ω] in
theorem exp_le_expenses (Q : Ω → ℤ) (p : Ω) : Real.exp (F.size p) ≤ F.expenses Q p :=
  (le_mul_of_one_le_left (Real.exp_pos _).le (tax_one _)).trans
    (le_mul_of_one_le_right (mul_pos (tax_pos _) (Real.exp_pos _)).le (qcost_one _))

def Narrow (w : Ω → ℝ) (Q : Ω → ℤ) :=
  ∀ D x, ∑ p ∈ F.hits D x, w p * F.expenses Q p ≤ 1/1024

omit [DecidableEq Ω] in
theorem narrow_of_light {u z : Ω → ℝ} (hd : ∀ x, (F.graph.hood x).card ≤ 9)
    (hw : ∀ p, 0 ≤ w p) (hu : F.Light u) (hz : F.Light z)
    (hb : ∀ p, w p * Real.exp (2*|(Q p:ℝ)|) ≤ u p + z p) : F.Narrow w Q := by
  intro D x
  refine (sum_le_sum (g := fun p => F.reserve u p + F.reserve z p) fun p _ => ?_).trans ?_
  · have hq : qcost (Q p) ≤ Real.exp (2*|(Q p:ℝ)|) := by
      unfold qcost
      linarith [Real.add_one_le_exp (2*|(Q p:ℝ)|),abs_nonneg (Q p:ℝ)]
    have hs := mul_le_mul_of_nonneg_right (F.tax_ban hd p) (Real.exp_pos (F.size p)).le
    rw [← Real.exp_add,← two_mul] at hs
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hs hq (qcost_pos _).le
      (Real.exp_pos _).le) (hw p)).trans ?_
    unfold reserve
    convert mul_le_mul_of_nonneg_right (hb p) (Real.exp_pos (2 * F.size p)).le using 1 <;> ring
  rw [sum_add_distrib]
  linarith [F.light_hits hd hu D x,F.light_hits hd hz D x]

end Mott.Catalogue

