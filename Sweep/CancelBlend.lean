module

public import Sweep.CancelPlan

/-! # Thinning the fine marks and taking the two marginal expectations -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}

variable {p : PairSettings} (H T₀ : Spray α)


omit [NeZero L] in
theorem cancel_fixed (hb : D.Built) (hp : p.Fits L Q)
    (h : P ⊆ U) (hq : ∀ x, |q x| ≤ 1) (s : α → Site L) (m : ℕ) :
    |(fair ι).law.eval (fun c => offDiagonal (D.run c) P q)| ≤
      (fair ι).law.eval (coarseLoss D P q p.n p.Λ (p.error α m) p.e p.γ p.b) +
      (fair ι).law.eval (fineLoss D s Q m p.k p.n p.Λ p.R p.δ p.γ p.b U) := by
  rw [← Weighted.eval_add]
  by_cases hP : (#P:ℝ) ≤ p.b
  · rw [← compensated_eval D hb h q p.n p.Λ]
    exact ((fair ι).law.abs_eval _).trans
      ((fair ι).law.eval_mono fun c _ => cancel_point D hb hp h hP q s m c)
  refine ((fair ι).law.abs_eval _).trans ((fair ι).law.eval_mono fun c _ => ?_)
  have hu := coarseLoss_low D (hp.error_nn α m) hp.ratio.le hp.loss.le hp.coarse hp.floor.le P q p.n c
  rw [flag_one (lt_of_not_ge hP),mul_one] at hu
  have he := hp.coarse
  have hh := hp.loss
  exact ((off_gross _ _ hq).trans hu).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (flag_nonneg _)))

theorem thin_expectation (hr : ∀ x, S.p x = H.p x * T₀.p x)
    (a b d : Finset α → ℝ) (ht : ∀ P U, P ⊆ U → |a P| ≤ b P + d U) :
    |S.law.eval (fun y => a (marks y))| ≤
    S.law.eval (fun y => b (marks y)) + H.law.eval (fun y => d (marks y)) := by
  rw [← draw_full,← draw_full _ b,draw_two S H T₀ hr,draw_two S H T₀ hr _ b]
  unfold draw
  simp only [univ_inter]
  rw [← Weighted.eval_add]
  refine (H.law.abs_eval _).trans (H.law.eval_mono fun y _ => ?_)
  rw [← Weighted.const_eval T₀.law T₀.total (d (marks y)),← Weighted.eval_add]
  exact (T₀.law.abs_eval _).trans (T₀.law.eval_mono fun z _ => ht _ _ inter_subset_left)

omit [NeZero L] in
theorem cancel_blend (hb : D.Built) (hp : p.Fits L Q)
    (hr : ∀ x, S.p x = H.p x * T₀.p x) (hq : ∀ x, |q x| ≤ 1)
    (s : α → Site L) (m : ℕ) :
    |covariance D S q| ≤
    (blend ι S).eval (fun a =>
      coarseLoss D (marks a.2) q p.n p.Λ (p.error α m) p.e p.γ p.b a.1) +
    (blend ι H).eval (fun a =>
      fineLoss D s Q m p.k p.n p.Λ p.R p.δ p.γ p.b (marks a.2) a.1) := by
  unfold covariance
  simp only [blend_reverse]
  exact thin_expectation S H T₀ hr
    (fun P => (fair ι).law.eval (fun c => offDiagonal (D.run c) P q))
    (fun P => (fair ι).law.eval (coarseLoss D P q p.n p.Λ (p.error α m) p.e p.γ p.b))
    (fun U => (fair ι).law.eval (fineLoss D s Q m p.k p.n p.Λ p.R p.δ p.γ p.b U))
    (fun _ _ h => cancel_fixed D hb hp h hq s m)

end Mott.Wind.Resolvent
