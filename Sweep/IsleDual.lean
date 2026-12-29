module

public import Sweep.IsleLost

/-! # Dual current estimate from a bounded primitive on disjoint small circuits -/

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

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

theorem primitive_test (hc : mesh f P = B) (h : primitiveOn f B q m)
    (hf : ∀ x, separation (s x) (s (f x)) ≤ 1) (hs : Crowded s Q) (v : Site L → ℝ) :
    (∑ x ∈ B, q x * v (s x)) ≤ #B * (m:ℝ)^2 + 512000 * Q * testSize v := by
  obtain ⟨p,hp,ht⟩ := h
  let u := fun x => v (s x)
  let w := fun x => Sweep.Chain.charge 1 v (s x)
  have he : (∑ x ∈ B, q x * u x) = ∑ x ∈ B, p (f x) * (u x - u (f x)) := by
    rw [sum_congr rfl (fun x hx => congrArg (· * u x) (hp x hx))]
    simp only [sub_mul,mul_sub,sum_sub_distrib,rotate hc (fun x => p x * u x)]
  have hh (x) (hx : x ∈ B) :
      p (f x) * (u x - u (f x)) ≤ (m:ℝ)^2 + w x + w (f x) := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) (ht _ ((closed hc _).mpr hx)) 2
    rw [sq_abs] at ha
    have hb : (u x - u (f x))^2 ≤ w x + w (f x) :=
      local_diff v (by decide) (hf x)
    linarith only [ha,hb,sq_nonneg (p (f x) - (u x-u (f x))),
      sq_nonneg (p (f x)),sq_nonneg (u x-u (f x))]
  refine he.trans_le ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,rotate hc w,sum_const,nsmul_eq_mul]
  have hw : ∑ x ∈ B, w x ≤ Q * ∑ a, Sweep.Chain.charge 1 v a :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ => Sweep.Chain.charge_pos _ _ _).trans
      (hs.sum _ (Sweep.Chain.charge_pos 1 v))
  have hv := mul_le_mul_of_nonneg_left (charge_sum (by decide : 0 < 1) v)
    (Nat.cast_nonneg (α := ℝ) Q)
  rw [Nat.cast_one,one_pow,mul_one] at hv
  linarith only [hw,hv]

theorem primitive_cost (hc : mesh f P = B) (h : primitiveOn f B q m)
    (hf : ∀ x, separation (s x) (s (f x)) ≤ 1) (hs : Crowded s Q) (hQ : 1 ≤ Q) :
    normCost (place s B) (datum B q) ≤ 2048000 * Q * (m:ℝ)^2 * #B := by
  have ht (v : Site L → ℝ) := primitive_test hc h hf hs v
  rw [show 2048000 * Q * (m:ℝ)^2 * #B = 4 * (#B * (m:ℝ)^2) * (512000 * Q) by ring]
  refine from_tests _ _ (by positivity) fun v => ?_
  exact (datum_sum B (fun x => q x * v (s x))).trans_le (ht v)

theorem primitive_vector (hc : mesh f P = B) (h : ∀ i, primitiveOn f B (q₃ i) m)
    (hf : ∀ x, separation (s x) (s (f x)) ≤ 1) (hs : Crowded s Q) (hQ : 1 ≤ Q) :
    chargeMass s q₃ B ≤ 6144000 * Q * (m:ℝ)^2 * #B := by
  have ht := sum_le_sum (s := univ) fun i _ => primitive_cost hc (h i) hf hs hQ
  rw [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,
    nsmul_eq_mul,Nat.cast_ofNat] at ht
  exact ht.trans_eq (by ring)

end Mott.Wind.Resolvent
