module

public import Sweep.VisitCalibrate
public import Sweep.TicketGram

/-! # Uniform independent sampling with replacement and the mean calibration defect -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem sample_one {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (i : α) (F : β → ℝ) :
    (unif (α → β)).eval (fun X => F (X i)) = (unif β).eval F := by
  rw [← unif_equiv (Equiv.piSplitAt i (fun _ => β)).symm,unif_prod]
  simp [Equiv.piSplitAt_symm_apply,Weighted.const_eval _ (unif_total _)]

theorem sample_two {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    {i j : α} (hij : i ≠ j) (F : β → β → ℝ) :
    (unif (α → β)).eval (fun X => F (X i) (X j)) =
      (unif β).eval (fun x => (unif β).eval (F x)) := by
  rw [← unif_equiv (Equiv.piSplitAt i (fun _ => β)).symm,unif_prod]
  refine Weighted.eval_congr _ fun x _ => ?_
  simpa [Equiv.piSplitAt_symm_apply,hij.symm] using
    sample_one (β := β) (⟨j,hij.symm⟩ : {j // j ≠ i}) (F x)

theorem sample_all (f : Wiring p) (k r : ℕ) :
    (unif (Fin r → Fin p)).eval (fun X => flag (∀ i, Long k f (X i))) =
      (Marked.mass k f)^r := by
  have he (X : Fin r → Fin p) :
      flag (∀ i, Long k f (X i)) = ∏ i, flag (Long k f (X i)) := by
    by_cases h : ∀ i, Long k f (X i)
    · simp [flag,h]
    rw [flag_zero h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (flag_zero hi)).symm
  rw [unif_eval,Marked.mass]
  simp only [he,← Fintype.prod_sum (κ := fun _ : Fin r => Fin p) (fun _ i => flag (Long k f i)),
    prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow]

open Tip
theorem mean_long (k : ℕ) (f : Wiring p) :
    (unif (Fin p)).eval (fun i => flag (Long k f i)) = Marked.mass k f := by
  rw [unif_eval,Fintype.card_fin,Marked.mass]

theorem mean_same (x : Fin p) (f : Wiring p) :
    (unif (Fin p)).eval (fun i => flag (f.SameCycle x i)) = lengthFrac f x := by
  rw [unif_eval,Fintype.card_fin,Atlas.flag_count]; rfl

theorem mean_bias [NeZero p] (hij : i ≠ j) (f : Wiring p) (k : ℕ) :
    (unif (Fin r → Fin p)).eval (fun X => bias k (X i) (X j) f) =
      (Marked.mass k f)^2 - 2*gramMass f := by
  rw [sample_two hij (fun x y => bias k x y f)]
  have he (x y) : pairLong k x y f = flag (Long k f x) * flag (Long k f y) := by
    by_cases h : Long k f x <;> simp [pairLong,flag,h]
  simp only [bias,he,Weighted.eval_sub,Weighted.eval_mul,mean_long,Weighted.eval_right,
    mean_same]
  rw [unif_eval,Fintype.card_fin,mass_repr,sq]

end Mott.Marks
