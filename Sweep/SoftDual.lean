module

public import Sweep.SoftGradient

/-! # Deterministic transport bound for the attenuated kernel -/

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


open Spray

variable (S : Spray α)

def Transport (B : Finset α) (c : Toss ι) (q b k : α → ℝ) :=
  ∀ u, Flat D B c u →
    ∑ z ∈ B, q z * u (D.run c z) =
      (∑ z ∈ B, b z * stepDiff S (D.run c) u z) + ∑ z ∈ B, leak S z * k z * u z

def toll (B : Finset α) (q b k : α → ℝ) :=
  ∑ z ∈ B, (2 * ((q z - b z)^2 + b z ^ 2) + 4 * leak S z * k z ^ 2)

theorem transport_cost (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    {b k : α → ℝ} (hr : Transport D S B c q b k) :
    kernelEnergy D S B q +
      ∑ z ∈ B, ((q z + stepDiff S (D.run c) (incoming D S B q) z - 2 * b z)^2 +
        leak S z * (incoming D S B q z - 2 * k z)^2) = toll S B q b k := by
  have he := incoming_dissipation D S hs hb hc q
  rw [hr _ (flat_incoming D S hs hb hc q),action,← sum_add_distrib,← sum_add_distrib,mul_sum] at he
  rw [energy_identity D S hs hb hc,toll,← sub_eq_zero]
  conv_lhs => rw [← sub_zero (_-_),← zero_mul (2:ℝ),← sub_eq_zero.mpr he]
  rw [← sum_sub_distrib,sum_mul]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  exact sum_eq_zero fun z _ => by ring

theorem transport_bound (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    {b k : α → ℝ} (hr : Transport D S B c q b k) :
    kernelEnergy D S B q ≤ toll S B q b k := by
  rw [← transport_cost D S hs hb hc hr]
  exact le_add_of_nonneg_right (sum_nonneg fun z _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (leak_nonneg S z) (sq_nonneg _)))

def Route (B : Finset α) (c : Toss ι) (q b : α → ℝ) :=
  ∀ u, Flat D B c u →
    ∑ z ∈ B, q z * u (D.run c z) =
      ∑ z ∈ B, b z * (u (D.run c z) - u z)

theorem route_bound (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    {b : α → ℝ} (hr : Route D B c q b) :
    kernelEnergy D S B q ≤ ∑ z ∈ B, (4 * q z ^ 2 + 10 * b z ^ 2) := by
  let k := fun z => -b z / (2 - S.p z)
  have ht (z : α) : 0 < 2-S.p z := by have := (S.bounds z).2; linarith
  have hk (z : α) : leak S z * k z = - S.p z * b z := by
    dsimp only [leak,k]
    have : 2-S.p z ≠ 0 := (ht z).ne'
    field_simp
  have h : Transport D S B c q b k := by
    intro u hu
    rw [hr _ hu,← sum_add_distrib]
    exact sum_congr rfl fun z _ => by rw [hk,stepDiff]; ring
  refine (transport_bound D S hs hb hc h).trans ?_
  unfold toll
  refine sum_le_sum fun z _ => ?_
  have hp : leak S z * k z ^ 2 ≤ b z ^ 2 := by
    rw [sq,← mul_assoc,hk]
    dsimp only [k]
    rw [← mul_div_assoc,div_le_iff₀ (ht z)]
    nlinarith only [mul_le_mul_of_nonneg_right (S.bounds z).2 (sq_nonneg (b z))]
  nlinarith only [hp,sq_nonneg (q z + b z),sq_nonneg (b z)]

end Mott.Wind.Resolvent
