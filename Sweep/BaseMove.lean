module

public import Sweep.CoilBill

/-! # Transport to a bond base point controls the current at the actual input site -/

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

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

variable {h H N k : ℕ} {F G W : X → X → ℝ → ℝ} {a e : ℝ}

omit [DecidableEq X] in
theorem weighted_test (s : X → Site L) (q : X → ℝ) (v : Site L → ℝ) :
    (∑ x, q x * v (s x))^2 ≤ normCost s q * testSize v := by
  have he : sobolev (fun x => (v x:ℂ)) = testSize v := by
    rw [sobolev,grid_eq]
    simp only [testSize,square,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h := weighted_pair (collect s (fun x => (q x:ℂ))) (fun z => (v z:ℂ))
  rw [collect_pair,he] at h
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,normCost] using h

omit [DecidableEq X] in
theorem transport_test {t : X → Site L} (hs : Crowded s Q)
    (hp : ∀ x, |q x| ≤ 1) (f : Equiv.Perm X)
    (he : ∀ x, separation (s x) (s (f x)) ≤ 1)
    (ht : ∀ x, t x = s x ∨ t x = s (f x)) (v : Site L → ℝ) :
    (∑ x, q x * v (s x)) ≤ (Fintype.card X + normCost t q) +
      (1+512000*Q) * testSize v := by
  let w := fun x => charge 1 v (s x)
  have hv (x : X) :
      q x * v (s x) ≤ q x * v (t x) + 1 + w x + w (f x) := by
    have hh : (v (s x) - v (t x))^2 ≤ w x + w (f x) := by
      rcases ht x with h|h <;> rw [h]
      · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg (charge_pos _ _ _) (charge_pos _ _ _)
      exact local_diff v (by decide) (he x)
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hp x) 2
    rw [sq_abs,one_pow] at hu
    linarith only [hh,hu,sq_nonneg (q x - (v (s x) - v (t x))),sq_nonneg (q x),
      sq_nonneg (v (s x) - v (t x))]
  refine (sum_le_sum fun x _ => hv x).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,Equiv.sum_comp f w]
  have hw : ∑ x, w x ≤ Q * (256000 * ((1:ℕ):ℝ)^2 * testSize v) :=
    (hs.sum (charge 1 v) (charge_pos _ _)).trans (mul_le_mul_of_nonneg_left
      (charge_sum (by decide : 0 < 1) v) (Nat.cast_nonneg _))
  push_cast at hw
  have hy := weighted_test t q v
  have hz := sq_nonneg (normCost t q - testSize v)
  have hq : ∑ x, q x * v (t x) ≤ normCost t q + testSize v := by
    nlinarith only [hy,hz,norm_pos t q,test_nonneg v]
  linarith only [hw,hq]

omit [DecidableEq X] in
theorem transport_norm {t : X → Site L} (hs : Crowded s Q)
    (hp : ∀ x, |q x| ≤ 1) (f : Equiv.Perm X)
    (he : ∀ x, separation (s x) (s (f x)) ≤ 1)
    (ht : ∀ x, t x = s x ∨ t x = s (f x)) :
    normCost s q ≤ 4 * (Fintype.card X + normCost t q) * (1+512000*Q) :=
  from_tests s q (by positivity) (transport_test hs hp f he ht)

end Sweep.Chain
