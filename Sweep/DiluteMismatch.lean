module

public import Sweep.DiluteShield

/-! # Controlling the change of a single charged activity between two boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

theorem Dilute.tilt_difference (H : Dilute G K n m B t) (h h' : ℝ) (p : Film S K n m) :
    closedW B h t p - closedW B h' t p ≤
      elapsed n m t * |h-h'| * shield (closedW B h t) (closedW B h' t) excess p := by
  let a := elapsed n m t * (h'-h) * (excess p:ℝ)
  let z := closedW B h t p
  let y := closedW B h' t p
  have ha : |a| = elapsed n m t * |h-h'| * |(excess p:ℝ)| := by
    unfold a
    rw [abs_mul,abs_mul,abs_of_pos (by linarith [H.beta] :
      0 < elapsed n m t),abs_sub_comm h' h]
  have hz : 0 ≤ z := H.nonneg _ _
  have he : y = z * Real.exp a := closed_shift _ _ _ _ _
  have hh : z-y ≤ |a| * z := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) hz,
      mul_le_mul_of_nonneg_left (neg_le_abs a) hz]
  rw [ha,mul_assoc] at hh
  have ht : 0 ≤ elapsed n m t := by linarith [H.beta]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht (abs_nonneg _)))
  rw [mul_comm]
  exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one)
    (abs_nonneg _) (hz.trans (le_max_left _ _))

theorem Dilute.mismatch (H : Dilute G K n m B t) (h h' : ℝ)
    (hr : (catalog G K n m).Profile r) (hr' : ∀ x, 0 ≤ r x)
    (hd : ∀ x, r x ≤ R → x ∈ D)
    (hδ : elapsed n m t * |h-h'| ≤ ε) (he : Real.exp (-R) ≤ ε)
    (hp : p ∈ (catalog G K n m).objects univ) (hx : x ∈ support p) :
    |closedW B h t p - (catalog G K n m).confine D (closedW B h' t) p| ≤
      ε * Real.exp (r x + (catalog G K n m).size p) *
        shield (closedW B h t) ((catalog G K n m).confine D (closedW B h' t)) excess p := by
  let F := catalog G K n m
  have hw := H.nonneg h p
  have hq := (qcost_pos (excess p)).le
  have h₁ : 1 ≤ Real.exp (r x + F.size p) :=
    Real.one_le_exp_iff.mpr (add_nonneg (hr' x) (F.size_nonneg p))
  unfold shield confine
  by_cases hc : support p ⊆ D
  · change F.supp p ⊆ D at hc
    rw [ite_eq_left hc]
    have hm : elapsed n m t * |h-h'| ≤ ε * Real.exp (r x + F.size p) :=
      hδ.trans (le_mul_of_one_le_right ((Real.exp_pos _).le.trans he) h₁)
    refine (abs_le.mpr ⟨?_,H.tilt_difference h h' p⟩).trans
      (mul_le_mul_of_nonneg_right hm (mul_nonneg (hw.trans (le_max_left _ _)) hq))
    have hh := H.tilt_difference h' h p
    unfold shield at hh
    rw [abs_sub_comm,max_comm] at hh
    unfold shield
    linarith only [hh]
  change ¬ F.supp p ⊆ D at hc
  rw [ite_eq_right hc,sub_zero,abs_of_nonneg hw,max_eq_left hw]
  have hb : R < r x + F.size p := lt_of_not_ge fun hb =>
    hc fun y hy => hd y ((hr p hp x hx y (F.graph.subset_near _ hy)).trans hb)
  have ha : 1 ≤ ε * Real.exp (r x + F.size p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.one_le_exp_iff]; linarith
  exact (le_mul_of_one_le_right hw (qcost_one _)).trans
    (le_mul_of_one_le_left (mul_nonneg hw hq) ha)

end Mott

