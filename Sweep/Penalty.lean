module

public import Sweep.Holding

/-! # Comparison with an immobile particle at a uniformly selected site -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  {A : Matrix X X ℝ} {D : Y → X → ℝ} {a u d R : ℝ}

theorem scalar_penalty (ha : 0 < a) (hu : 0 ≤ u) (h : 2*u ≤ a) :
    (a-2*d) * Real.exp ((2*d-2*u)/a) ≤ a-u := by
  rw [sub_div,Real.exp_sub,div_eq_mul_inv (Real.exp _), ← mul_assoc,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h₁ : a - 2*d ≤ a * Real.exp (-(2*d/a)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha.le)
    field_simp
    linarith
  have h₂ : a ≤ (a - u) * Real.exp (2*u/a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0 ≤ a-u))
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h hu]
  rw [Real.exp_neg, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at h₁
  exact h₁.trans h₂

theorem penalty (ha : PositiveOff A) (hu : ∀ i x, 0 ≤ D i x)
    (hd : ∀ x, ∑ i, D i x ≤ Fintype.card Y * d)
    (hr : ∀ i x, D i x ≤ R) (hr' : d ≤ R) (x y : X) :
    Fintype.card Y * exp A x y ≤
      Real.exp (2*d) * ∑ i, exp (A - diagonal (D i)) x y := by
  obtain ⟨b,_,hb⟩ := exists_shift ha (max (2*R) 1)
  have h₀ (x : X) : 0 < A x x + b := one_pos.trans_le ((le_max_right _ _).trans (hb x))
  have h₁ (x : X) : 2*R ≤ A x x + b := (le_max_left _ _).trans (hb x)
  let B := A + (b-2*d) • (1 : Matrix X X ℝ)
  let K := fun i => (A - diagonal (D i)) + b • (1 : Matrix X X ℝ)
  let q := fun i x y => if x = y then (2*d-2*D i x)/(A x x+b) else 0
  have hp (x y) : 0 ≤ B x y := by
    by_cases h : x = y
    · subst y
      simp only [B,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_eq,mul_one]
      linarith only [h₁ x,hr']
    simpa [B,Matrix.one_apply,h] using ha x y h
  have hh (i : Y) (x y : X) : B x y * Real.exp (q i x y) ≤ K i x y := by
    by_cases h : x = y
    · subst y
      simp only [B,K,q,Matrix.add_apply,Matrix.sub_apply,diagonal_apply_eq,Matrix.smul_apply,
        smul_eq_mul,Matrix.one_apply_eq,mul_one,↓reduceIte,← add_sub_assoc,
        sub_add_eq_add_sub]
      exact scalar_penalty (h₀ x) (hu i x) (by linarith only [hr i x,h₁ x])
    simp [B,K,q,h]
  have hq (x y : X) : 0 ≤ ∑ i, q i x y := by
    by_cases h : x = y
    · subst y
      simp only [q,↓reduceIte,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
        ← mul_sum]
      exact div_nonneg (by linarith only [hd x]) (h₀ x).le
    simp [q,h]
  have h := weighted_heat hp hh hq x y
  simp only [B,K,Mott.exp_shift,Matrix.smul_apply,smul_eq_mul,← mul_sum,
    Real.exp_sub] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos b)
  have ht := mul_le_mul_of_nonneg_left h (Real.exp_pos (2*d)).le
  convert ht using 1 <;> field_simp

end Kernel
end Sweep
