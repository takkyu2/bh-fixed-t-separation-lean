module

public import Sweep.GrandSpread
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Differentiating the finite charged gas in chemical potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

def totalQ (A : Finset (Film S K n m)) : ℝ := charge excess A

omit [NeZero K] in
theorem deriv_bag (B : Matrix S S ℝ) (h t : ℝ) (A : Finset (Film S K n m)) :
    HasDerivAt (fun b => ∏ p ∈ A, closedW B b t p)
      ((∏ p ∈ A, closedW B h t p) * (elapsed n m t * totalQ A)) h := by
  have he : (fun b => ∏ p ∈ A, closedW B b t p) =
      fun b => (∏ p ∈ A, closedW B h t p) *
        Real.exp (elapsed n m t * (b-h) * totalQ A) := by
    funext b
    simp_rw [closed_shift B h b]
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
    simp [totalQ,charge]
  rw [he]
  have hh := ((((hasDerivAt_id' h).sub_const h).const_mul
    (elapsed n m t)).mul_const (totalQ A)).exp.const_mul (∏ p ∈ A, closedW B h t p)
  simpa only [sub_self,mul_zero,zero_mul,Real.exp_zero,one_mul,mul_one] using hh

theorem deriv_mass (G : Vicinity S) (B : Matrix S S ℝ) (h t : ℝ)
    (f : Finset (Film S K n m) → ℝ) :
    let F := catalog G K n m
    HasDerivAt (fun b => F.massOn (closedW B b t) univ f)
      (elapsed n m t * F.massOn (closedW B h t) univ (fun A => totalQ A * f A)) h := by
  let F := catalog G K n m
  have hh := HasDerivAt.fun_sum (u := F.bags univ)
    (fun A _ => (deriv_bag B h t A).mul_const (f A))
  convert hh using 1
  · rfl
  rw [massOn,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem deriv_Z (K n m : ℕ) [NeZero K] (G : Vicinity S) (B : Matrix S S ℝ) (h t : ℝ) :
    let F := catalog G K n m
    HasDerivAt (fun b => F.partition (closedW B b t) univ)
      (elapsed n m t * F.massOn (closedW B h t) univ totalQ) h := by
  simpa only [massOn_const,mul_one] using
    deriv_mass G B h t (fun _ : Finset (Film S K n m) => 1)

end Mott

