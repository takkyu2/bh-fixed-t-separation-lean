module

public import Sweep.LiveFlip
public import Sweep.ChainRoute

/-! # The actual doubly stochastic matrix on the surviving vertices -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

def wire (f : Perm α) (B : Finset α) : Matrix B B ℝ :=
  Matrix.of fun z y => if f z = y.val then 1 else 0

omit [Fintype α] in
theorem wire_transition (hf : ∀ z, f z ∈ B ↔ z ∈ B)
    (q : α → ℝ) (z : B) :
    ((wire f B)ᵀ *ᵥ (fun x => q x)) (z:B) = q (f.symm z) := by
  let w : B := ⟨f.symm z,(hf (f.symm z)).mp (by simp)⟩
  have he (y : B) : f y = z.val ↔ y = w := by
    rw [← Equiv.eq_symm_apply,← Subtype.val_inj]
  simp only [wire,mulVec,dotProduct,transpose_apply,Matrix.of_apply,he,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq',ite_eq_left (mem_univ w)]

omit [Fintype α] in
theorem wire_markov (hf : ∀ z, f z ∈ B ↔ z ∈ B) : Markov (wire f B) := by
  refine ⟨fun x y => ?_,fun x => ?_,fun y => ?_⟩
  · simp only [wire,Matrix.of_apply]
    split <;> norm_num
  · let z : B := ⟨f x,(hf _).mpr x.property⟩
    have he (y : B) : f x = y.val ↔ z = y := by rw [← Subtype.val_inj]
    simp [wire,he]
  simpa only [mulVec,dotProduct,transpose_apply,mul_one] using wire_transition hf (fun _ => 1) y

def live (B : Finset α) (c : Toss ι) : Matrix B B ℝ :=
  (1/2:ℝ) • (wire (D.run c) B + wire (D.run (complement D B c)) B)

omit [Fintype ι] in
theorem live_markov (hb : D.Built) (hc : mesh (D.run c) P = B) : Markov (live D B c) := by
  have ha := wire_markov (closed hc)
  have hb' := wire_markov (complement_closed D hb hc)
  simp only [Markov,live,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
    ← mul_sum,sum_add_distrib,ha.2.1,ha.2.2,hb'.2.1,hb'.2.2]
  exact ⟨fun x y => mul_nonneg (by norm_num) (add_nonneg (ha.1 _ _) (hb'.1 _ _)),by norm_num⟩

omit [Fintype ι] in
theorem live_transition (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (z : B) :
    ((live D B c)ᵀ *ᵥ (fun x => q x)) z =
      (q ((D.run c).symm z) + q ((D.run (complement D B c)).symm z))/2 := by
  rw [live,transpose_smul,transpose_add,smul_mulVec,add_mulVec,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,wire_transition (closed hc),wire_transition (complement_closed D hb hc)]
  ring

end Mott.Wind.Resolvent
