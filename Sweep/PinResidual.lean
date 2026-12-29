module

public import Sweep.PinSigned

/-! # Square completion with a nonnegative multiple of the retained flow -/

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


def mainTerm (P : Finset α) (c : Toss ι) (q : α → ℝ) :=
  flow q (mesh (D.run c) P)

def residual (P : Finset α) (c : Toss ι) (w a₀ : Finset α → ℝ) (q : α → ℝ) :=
  deviation D P c w q + (1 + a₀ (mesh (D.run c) P)) * mainTerm D P c q

theorem signed_square (hb : D.Built) (P : Finset α) (w a₀ : Finset α → ℝ) (q : α → ℝ) :
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      let M := mainTerm D P c q
      w B * arcPower (D.run c) P q + (1+2*a₀ B) * M^2 +
        (residual D P c w a₀ q - M)^2) =
    ((fair ι).law.eval fun c =>
      w (mesh (D.run c) P) * energy D (mesh (D.run c) P) P q +
        (residual D P c w a₀ q)^2) := by
  let Y := (fair ι).law
  have h := signed_balance D hb P w q
  simp only [Weighted.eval_add] at h ⊢
  rw [h,← Y.eval_add,← Y.eval_add,← Y.eval_add,← Y.eval_add]
  refine Y.eval_congr fun c _ => ?_
  unfold residual mainTerm
  ring

theorem signed_bound (hb : D.Built) (P : Finset α) (w a₀ : Finset α → ℝ) (q : α → ℝ)
    (ha : ∀ B, 0 ≤ a₀ B) :
    ((fair ι).law.eval fun c =>
      w (mesh (D.run c) P) * arcPower (D.run c) P q +
        (mainTerm D P c q)^2) ≤
    ((fair ι).law.eval fun c =>
      w (mesh (D.run c) P) * energy D (mesh (D.run c) P) P q +
        (residual D P c w a₀ q)^2) := by
  rw [← signed_square D hb]
  refine Weighted.eval_mono _ fun c _ => ?_
  exact (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg zero_le_two (ha _))))).trans
      (le_add_of_nonneg_right (sq_nonneg _))

end Mott.Wind.Resolvent
