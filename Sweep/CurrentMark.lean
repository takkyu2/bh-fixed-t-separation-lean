module

public import Sweep.CurrentSeal
public import Mott.Twist

/-! # The signed one-step current and the projected physical propagator -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def walk (L : ℕ) (v g : ℝ) : M L :=
  bulk L (v*g) v + shift L v g • (1 : M L)

def insertWeight (v g : ℝ) (q : Event L → ℝ) : M L :=
  .of fun x y => ∑ e, if advance x e = y then rate v g x e * q e else 0

theorem walk_action (v g : ℝ) (x : Config L) (f : Config L → ℝ) :
    ∑ y, walk L v g x y * f y =
      ∑ e, rate v g x e * f (advance x e) := by
  have hf (e : Event L) : visit ∅ e = 0 := by cases e <;> simp [visit]
  have hu : changed v (amplified v) (∅ : Finset (Label L)) = fun _ => v := by
    ext; simp [changed]
  simpa only [walk,bulk,counted,hu,hf,mul_zero,Real.exp_zero,mul_one] using
    counted_action v g ∅ x f

theorem walk_symm (L : ℕ) (v g : ℝ) : (walk L v g)ᵀ = walk L v g := by
  rw [walk,transpose_add,bulk_symm,transpose_smul,transpose_one]

theorem walk_commute (v g : ℝ) : Commute (joiner H₀) (walk L v g) :=
  (commutes H₀ _ (bulk_rename (v*g) v)).add_right
    ((Commute.one_right _).smul_right _)

theorem marked_action (v g : ℝ) (q : Event L → ℝ) (x : Config L) (f : Config L → ℝ) :
    ∑ y, insertWeight v g q x y * f y =
      ∑ e, rate v g x e * q e * f (advance x e) := by
  simp only [insertWeight,of_apply,sum_mul]
  rw [sum_comm]; simp [ite_mul]

theorem flip_event (x y : Config L) (e : Edge L) (j : Label L) :
    x j = src e ∧ Function.update x j (dst e) = y ↔
    y j = src (Mott.reverseEdge L e) ∧ Function.update y j (dst (Mott.reverseEdge L e)) = x := by
  have h : src (Mott.reverseEdge L e) = dst e := (Mott.reverse_edge e 0).1
  have k : dst (Mott.reverseEdge L e) = src e := (Mott.reverse_edge e 0).2.1
  rw [h,k]
  constructor <;> rintro ⟨hx,rfl⟩ <;> simp [← hx]

def Oriented (q : Event L → ℝ) :=
  q none = 0 ∧ ∀ e j, q (some (Mott.reverseEdge L e,j)) = -q (some (e,j))

theorem mark_skew (v g : ℝ) (h : Oriented q) :
    (insertWeight v g q)ᵀ = -insertWeight v g q := by
  ext x y
  simp only [transpose_apply,Matrix.neg_apply,insertWeight,of_apply,Fintype.sum_option]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [rate,advance,Option.elim_none,Option.elim_some,h.1,mul_zero,
    ite_self,zero_add,ite_mul,zero_mul,← ite_and,← sum_neg_distrib]
  conv_lhs => rw [← Equiv.sum_comp (Mott.reverseEdge L)]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  rw [h.2]
  split_ifs with h₁ h₂ h₃
  · ring
  · exact False.elim (h₂ (and_comm.mp ((flip_event x y e j).mpr (and_comm.mp h₁))))
  · exact False.elim (h₁ (and_comm.mp ((flip_event x y e j).mp (and_comm.mp h₃))))
  norm_num

end Sweep.Current
