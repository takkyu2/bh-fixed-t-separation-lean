module

public import Sweep.SlotClip
public import Sweep.MacroBridge

/-! # Discarding short physical cycles by averaging independent marks on the compressed film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}

open Spray
variable {p : ℕ} {r ξ : ℝ}


open Recorder

def below (ξ : ℝ) (u : Fin p ↪ α) (q : α → ℝ) (f : Perm α) :=
  self q f - through squares (sizeCut p ξ) u q f

theorem below_sum (ξ : ℝ) (u : Fin p ↪ α) (q : α → ℝ) (f : Perm α) :
    below ξ u q f = ∑ C ∈ loops f,
      if ((sectionLabels u C).card:ℝ) < ξ*p then cost q C else 0 := by
  rw [below,self,through,← sum_sub_distrib]
  refine sum_congr rfl fun C _ => ?_
  simp only [Recorder.squares,jet_square,cost,sizeCut]
  split_ifs <;> simp_all only [one_mul,sub_self,zero_mul,sub_zero] <;> linarith

theorem below_bound (ξ : ℝ) (u : Fin p ↪ α) (q : α → ℝ) (f : Perm α) :
    0 ≤ below ξ u q f ∧ below ξ u q f ≤ self q f := by
  rw [below_sum,self]
  constructor
  · refine sum_nonneg fun C _ => ?_
    split <;> first | exact cost_nonneg _ _ | exact le_rfl
  refine sum_le_sum fun C _ => ?_
  split <;> first | exact le_rfl | exact cost_nonneg _ _

theorem cap_below (u : Fin p ↪ α) (ht : transversal f T) (hz : ∀ z ∉ T, q z = 0)
    {M : ℕ} (hl : ∀ C ∈ loops f, #(clip T C) ≤ #(sectionLabels u C)*M)
    (hp : 0 < r) (hu : r ≤ 1/2) (he : ξ*p*M*r ≤ 1/2) :
    let S := uniformPins T hp hu
    below ξ u q f ≤ 2 * (@Spray.law T _ (fun i j => propDecidable (i = j)) S).eval
      (fun a => removedPower (reduced f T) (marks a) (datum T q)) := by
  intro S
  let _ : DecidableEq T := fun i j => propDecidable (i = j)
  have hh (a : Toss T) :
      removedPower (reduced f T) (marks a) (datum T q) =
        ∑ C ∈ loops f, flag (Disjoint (clip T C) (marks a)) * cost q C := by
    rw [removedPower,dark,sum_filter]
    simp only [flag,ite_mul,one_mul,zero_mul,← clip_cost hz]
    exact (clip_sum ht (fun B => if Disjoint B (marks a) then cost (datum T q) B else 0)).symm
  rw [below_sum]
  simp only [hh,Weighted.eval_sum,Weighted.eval_right,mul_sum]
  refine sum_le_sum fun C hc => ?_
  split
  · rename_i h
    have ht' : ∑ z ∈ clip T C, S.p z ≤ 1/2 := by
      simp only [S,uniformPins,sum_const,nsmul_eq_mul]
      apply le_trans _ he
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have hh' := Nat.cast_le (α:=ℝ) |>.mpr (hl C hc)
      rw [Nat.cast_mul] at hh'
      exact hh'.trans (mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _))
    have hb : 1 - ∑ z ∈ clip T C, S.p z ≤ S.law.eval (fun a => flag (Disjoint (clip T C) (marks a))) :=
      missed_lower S _ (clip_mem_loops ht hc)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (cost_nonneg _ _) (by linarith only [ht',hb])
  exact mul_nonneg zero_le_two (mul_nonneg
    (S.law.eval_nonneg fun _ _ => flag_nonneg _) (cost_nonneg _ _))

end Mott.Wind.Resolvent
