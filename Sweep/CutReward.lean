module

public import Sweep.CutCycle

/-! # Preservation of charges, self winding and the covering coordinate -/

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


variable {T : Finset α}

theorem reduced_self (f : Perm α) (h : ∀ z ∉ T, q z = 0) :
    self (datum T q) (reduced f T) = self q f := by
  rw [point_form,point_form]
  refine Eq.trans ?_ (cut_sum (T := T) (q := fun z => q z *
    ∑ y, if f.SameCycle z y then q y else 0) (fun z hz => by rw [h z hz,zero_mul]))
  refine sum_congr rfl fun x _ => ?_
  simp only [datum,reduced_same]
  exact congrArg (q x * ·) (cut_sum
    (q := fun y => if f.SameCycle x y then q y else 0) (fun z hz => by simp [h z hz]))

theorem reduced_flow (h : ∀ z ∉ T, q z = 0) : flow (datum T q) univ = flow q univ := cut_sum h

theorem reduced_label {Y : Type} (p : α → Y) (f : Perm α)
    (h : ∀ z ∉ T, p (f z) = p z) (x : T) :
    p (reduced f T x) = p (f x) := by
  have ht (y : α) (hy : Arc f T x y) : p (f y) = p (f x) := by
    induction hy with
    | start => rfl
    | pass _ hn ih => exact (h _ hn).trans ih
  have he := ht _ (next_arrival f x.property).2
  rwa [Equiv.apply_symm_apply] at he

omit [Fintype ι] in
theorem compressed_lift {p : α → ℝ} {L : ℕ} (hb : D.Built) (ha : Active D T)
    (hf : Lifted D q p L) (ht : ∀ c z, z ∉ T → p (D.run c z) = p z) :
    Lifted (compressed D hb ha) (datum T q) (datum T p) L := by
  intro c x
  change |q x| ≤ 1 ∧ ∃ i : ℤ, q x = p (reduced (D.run c) T x) - p x + L * (i:ℝ)
  rw [reduced_label p _ (ht c)]
  exact hf c x

end Mott.Wind.Resolvent
