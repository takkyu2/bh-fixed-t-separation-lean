module

public import Sweep.TiltDeriv

/-! # A lower bound for the slope of the mean charge -/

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

def chargeMean (G : Vicinity S) (K n m : ℕ) [NeZero K] (B : Matrix S S ℝ) (t h : ℝ) :=
  (catalog G K n m).mean (closedW B h t) (fun p => (excess p:ℝ)) univ

theorem chargeMean_eq (G : Vicinity S) (K n m : ℕ) [NeZero K] (B : Matrix S S ℝ) (t h : ℝ) :
    chargeMean G K n m B t h = (catalog G K n m).localMean (closedW B h t) univ totalQ := by
  unfold chargeMean mean localMean totalQ charge
  simp only [Int.cast_sum]

theorem variance_algebra {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
    (F : Catalogue V Ω) (w : Ω → ℝ) (f : Finset Ω → ℝ) (a : ℝ) :
    F.massOn w univ (fun A => (f A - a)^2) =
      F.massOn w univ (fun A => f A * f A) - 2*a*F.massOn w univ f + F.partition w univ * a^2 := by
  rw [← F.massOn_mul,← F.massOn_sub,← F.massOn_const,← F.massOn_add]
  exact F.massOn_congr fun _ _ => by ring

theorem Dilute.mean_deriv (H : Dilute G K n m B t) (h : ℝ) :
    HasDerivAt (chargeMean G K n m B t)
      (elapsed n m t * (catalog G K n m).localMean (closedW B h t) univ
        (fun A => (totalQ A - chargeMean G K n m B t h)^2)) h := by
  let F := catalog G K n m
  have hp := F.partition_pos (H.nonneg h) univ
  have hh := (deriv_mass G B h t (totalQ (S := S) (K := K) (m := m) (n := n))).div
    (deriv_Z K n m G B h t) hp.ne'
  convert hh using 1
  · funext b; exact chargeMean_eq _ _ _ _ _ _ _
  rw [chargeMean_eq,localMean,localMean,variance_algebra]
  change 0 < (catalog G K n m).partition (closedW B h t) univ at hp
  field_simp
  ring

theorem Dilute.mean_deriv_ge (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) :
    Fintype.card S * compression m (elapsed n m t) ≤ deriv (chargeMean G K n m B t) h := by
  rw [(H.mean_deriv h).deriv]
  have hp := compression_pos m (elapsed n m t)
  exact (le_mul_of_one_le_left (by positivity) (by linarith [H.beta] :
    1 ≤ elapsed n m t)).trans (mul_le_mul_of_nonneg_left (H.grand_spread hh _)
      (by linarith [H.beta]))

end Mott

