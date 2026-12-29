module

public import Sweep.CancelBlend

/-! # Reversible encounters for a general signed test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}


def halfTurn (P U : Finset α) (n : ℕ) (Λ : ℝ) (x y z : α)
    (w : Toss ι → ℝ) (c : Toss ι) :=
  conductance D P U n Λ x y z c * (w c + w (twistInput D z c)) / 2

theorem turn_mean (hb : D.Built) (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (w : Toss ι → ℝ) (n : ℕ) (Λ : ℝ) (z : α) :
    (fair ι).law.eval (halfTurn D P U n Λ x y z w) =
    (fair ι).law.eval (fun c => conductance D P U n Λ x y z c * w c) := by
  let t := fun c => conductance D P U n Λ x y z c * w c
  have he (c) : halfTurn D P U n Λ x y z w c = 2⁻¹ * (t c + t (twistInput D z c)) := by
    unfold halfTurn t
    rw [conductance_symmetric D hb h hx hy hn]
    ring
  rw [show halfTurn D P U n Λ x y z w = _ from funext he,
    Weighted.eval_mul,Weighted.eval_add,twist_average]
  change 2⁻¹ * ((fair ι).law.eval t + (fair ι).law.eval t) = (fair ι).law.eval t
  ring

theorem reversible (hb : D.Built) (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (w : Toss ι → ℝ) (n : ℕ) (Λ : ℝ) :
    |(fair ι).law.eval w| ≤ (fair ι).law.eval fun c =>
      |1-intensity D P U n Λ x y c| * |w c| + ∑ z, |halfTurn D P U n Λ x y z w c| := by
  let t (c : Toss ι) := (1-intensity D P U n Λ x y c) * w c +
    ∑ z, halfTurn D P U n Λ x y z w c
  have he : (fair ι).law.eval w = (fair ι).law.eval t := by
    unfold t
    rw [Weighted.eval_add,Weighted.eval_sum]
    simp only [turn_mean D hb h hx hy hn]
    rw [← Weighted.eval_sum,← Weighted.eval_add]
    refine Weighted.eval_congr _ fun c _ => ?_
    rw [← sum_mul,intensity]; ring
  rw [he]
  refine ((fair ι).law.abs_eval _).trans (Weighted.eval_mono _ fun c _ => ?_)
  unfold t
  exact (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_sum_le_sum_abs _ _))

omit [Fintype ι] in
theorem joint_le (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y) (q : α → ℝ) (n : ℕ) (c : Toss ι) :
    jointSignal D P q n x y c ≤ signalTotal D P q n c := by
  have hh (u v) : 0 ≤ jointSignal D P q n u v c :=
    sum_nonneg fun z _ => mul_nonneg (flag_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (single_le_sum (fun v _ => hh x v) (mem_erase.mpr ⟨hn.symm,hy⟩)).trans
    (single_le_sum (fun u _ => sum_nonneg fun v _ => hh u v) hx)

end Mott.Wind.Resolvent.Lace
