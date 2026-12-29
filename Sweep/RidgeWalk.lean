module

public import Sweep.RidgeHeight
public import Sweep.RidgeDistance

/-! # The covered first variation is a gradient on every short neighborhood -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

omit [NeZero L] in
theorem UnitRange.power (h : UnitRange K s) (hk : Markov K) (hp : 0 < (K^n) x y) :
    separation (s x) (s y) ≤ n := by
  induction n generalizing x with
  | zero =>
    by_cases he : x = y
    · subst x
      exact (Mott.sep_self _).le
    simp only [pow_zero,Matrix.one_apply,ite_eq_right he,lt_self_iff_false] at hp
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply] at hp
    obtain ⟨z,hz⟩ : ∃ z, 0 < K x z * (K^n) z y := by
      by_contra! hn
      exact hp.not_ge (sum_nonpos fun z _ => hn z)
    have h₁ := pos_of_mul_pos_left hz ((hk.pow n).1 _ _)
    have h₂ := pos_of_mul_pos_right hz (hk.1 _ _)
    exact (sep_triangle _ (s z) _).trans ((Nat.add_le_add (h _ _ h₁) (ih h₂)).trans_eq (by omega))

omit [NeZero L] in
theorem Lift.first_bound {p : X → ℝ} (hf : Lift K q p L) (hk : Markov K)
    (n : ℕ) (x z : X) : |first K q n x z| ≤ n * (slow K ^ n) x z := by
  rw [first,Matrix.of_apply,← walk_value K q]
  exact (walk_abs hk _ _ _ _ _).trans (hf.mono hk fun _ h => h.1)

theorem Lift.local_first {z : X} (hf : Lift K q (location s i) L)
    (hk : Markov K) (hs : UnitRange K s) (hn : 2*n < L)
    (hx : 8 * separation (s y) (s x) ≤ L) (hz : 8 * separation (s y) (s z) ≤ L) :
    first K q n x z = (height s i y z-height s i y x) * (slow K ^ n) x z := by
  rcases (hk.slow_markov.pow n).1 x z |>.eq_or_lt with he|he
  · have h := hf.first_bound hk n x z
    rw [← he,mul_zero] at h ⊢
    exact abs_nonpos_iff.mp h
  have ht := hs.lazy.power hk.slow_markov he
  rw [first,Matrix.of_apply,← walk_value K q]
  exact le_antisymm (hf.mono hk fun _ h => (height_eq hx hz hn ht h).le)
    (hf.mono hk fun _ h => (height_eq hx hz hn ht h).ge)

end Sweep.Chain
