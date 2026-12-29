module

public import Sweep.ReservePair

/-! # Mixing of fields with independent local routing conditional on the polymer gas -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ} {x y : Site L}
variable [NeZero K] [NeZero L]
  {f g : Finset (Film (Site L) K n m) → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (hl : width d ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)

theorem cov_error {u v U V G ε : ℝ} (hu : |u| ≤ 1) (hv : |V| ≤ 1)
    (hu' : |u-U| ≤ ε) (hv' : |v-V| ≤ ε) (hg : |G-U*V| ≤ ε) :
    |G-u*v| ≤ 3 * ε := by
  have hx : |u*(v-V)| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv'
  have hy : |(u-U)*V| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hu'
  rw [abs_le] at hx hy hg ⊢
  constructor <;> linarith only [hx,hy,hg]

include hl hd hh in
theorem grand_covariance
    (hf : (catalog (cubicGraph L) K n m).Local (sheet m (ball x d)) f)
    (hg : (catalog (cubicGraph L) K n m).Local (sheet m (ball y d)) g)
    (hs : 2*R+1 < separation x y) :
    |(grand H h).eval (fun Z => f Z * g Z) -
      (grand H h).eval f * (grand H h).eval g| ≤ 3 * pairSlack m d R := by
  have hu := grand_pair H hl hd hh hf
    ((catalog (cubicGraph L) K n m).local_one (sheet m (ball y d))) hs
  have hv := grand_pair H hl hd hh ((catalog (cubicGraph L) K n m).local_one
    (sheet m (ball x d))) hg hs
  simp only [mul_one,one_mul,Weighted.eval_const,nearby_total] at hu hv
  exact cov_error (Weighted.abs_upper _ (grand_total' H _) (fun A _ => by
      rw [abs_of_nonneg (hf.1 A).1]; exact (hf.1 A).2))
    (Weighted.abs_upper _ (nearby_total H _ _ _) (fun A _ => by
      rw [abs_of_nonneg (hg.1 A).1]; exact (hg.1 A).2))
    hu hv (grand_pair H hl hd hh hf hg hs)

variable {I : Type} {P : Weighted I} {u v : Finset (Film (Site L) K n m) × I → ℝ}

include hl hd hh in
theorem grand_mixed (hp : P.total = 1)
    (hu : ∀ i ∈ P.dom, (catalog (cubicGraph L) K n m).Local (sheet m (ball x d))
      (fun A => u (A,i)))
    (hv : ∀ i ∈ P.dom, (catalog (cubicGraph L) K n m).Local (sheet m (ball y d))
      (fun A => v (A,i)))
    (hs : 2*R+1 < separation x y)
    (hi : ∀ A, P.eval (fun i => u (A,i) * v (A,i)) =
      P.eval (fun i => u (A,i)) * P.eval (fun i => v (A,i))) :
    let W := (grand H h).paired P
    |W.eval (fun z => u z * v z) - W.eval u * W.eval v| ≤ 3 * pairSlack m d R := by
  intro W
  simp only [W,Weighted.paired_eval,hi]
  exact grand_covariance H hl hd hh (Local.average P hp (g := fun i A => u (A,i)) hu)
    (Local.average P hp (g := fun i A => v (A,i)) hv) hs

end Mott.Spatial
