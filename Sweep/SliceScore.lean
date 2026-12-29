module

public import Sweep.SliceMean

/-! # Variance increments for two nested windows -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


def score (P : Weighted Ω) (Z : Ω → A) (f : Ω → ℝ) :=
  P.eval fun x => P.forecast Z f x ^ 2

theorem score_range (Z : Ω → A) {f : Ω → ℝ} (hp : P.total = 1) (hb : 0 ≤ b)
    (hf : ∀ x ∈ P.dom, |f x| ≤ b) : P.score Z f ∈ Set.Icc 0 (b^2) := by
  refine ⟨P.eval_nonneg fun _ _ => sq_nonneg _,P.eval_upper hp fun x _ => ?_⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (labelMean_bound Z hb hf _) _

variable {B : Type} {U : Ω → B}

theorem projected (P : Weighted Ω) (Z : Ω → A) (f : Ω → ℝ) : sees Z (P.forecast Z f) :=
  fun _ _ h => congrArg (P.labelMean Z f) h

theorem sees.bigger {f : Ω → ℝ} (hf : sees Z f) (h : refines U Z) : sees U f :=
  fun _ _ he => hf (h he)

theorem score_step (P : Weighted Ω) (f : Ω → ℝ) (h : refines U Z) :
    P.eval (fun x => (P.forecast U f x - P.forecast Z f x)^2) =
    P.score U f - P.score Z f := by
  have h₁ := P.orthogonal f (P.projected Z f)
  have h₂ := P.orthogonal f ((P.projected Z f).bigger h)
  have he : 2*(P.eval (fun x => P.forecast Z f x * (f x - P.forecast U f x)) -
      P.eval (fun x => P.forecast Z f x * (f x - P.forecast Z f x))) = 0 := by
    rw [h₁,h₂,sub_self,mul_zero]
  refine Eq.trans ?_ ((congrArg ((P.score U f - P.score Z f) + ·) he).trans (add_zero _))
  rw [score,score,← eval_sub,← eval_sub,← eval_mul,← eval_add]
  exact P.eval_congr fun x _ => by ring

theorem score_mono (P : Weighted Ω) (f : Ω → ℝ) (h : refines U Z) :
    P.score Z f ≤ P.score U f := by
  rw [← sub_nonneg,← P.score_step f h]
  exact P.eval_nonneg fun _ _ => sq_nonneg _

theorem weak_price (hp : P.total = 1) (f : Ω → ℝ) {g : Ω → ℝ} (h : refines U Z)
    (hg : sees U g) (hb : ∀ x ∈ P.dom, |g x| ≤ 1) {δ : ℝ} (hd : 0 ≤ δ)
    (he : P.score U f - P.score Z f ≤ δ^2) :
    |P.eval (fun x => g x * (f x - P.forecast Z f x))| ≤ δ := by
  have hm : P.eval (fun x => g x ^ 2) ≤ 1 := P.eval_upper hp fun x hx => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb _ hx)
  rw [← sub_zero (P.eval _),← P.orthogonal f hg,← eval_sub]
  simp only [← mul_sub,sub_sub_sub_cancel_left]
  apply le_of_sq_le_sq _ hd
  rw [sq_abs]
  refine (P.cauchy _ _).trans ?_
  refine (mul_le_of_le_one_left (P.eval_nonneg fun _ _ => sq_nonneg _) hm).trans ?_
  rw [P.score_step _ h]
  exact he

end Mott.Weighted
