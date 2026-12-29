module

public import Sweep.ProbeLaw
public import Sweep.LevelChain

/-! # Grand canonical and centered canonical normalizers on finite bags -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def fixed (w : Ω → ℝ) (Q : Ω → ℤ) (j : ℤ) :=
  flag (j = 0) / F.coeff w Q univ 0

def freeLevel (w : Ω → ℝ) (_ : ℤ) := (F.partition w univ)⁻¹

def localMean (w : Ω → ℝ) (D : Finset V) (f : Finset Ω → ℝ) :=
  F.massOn w D f / F.partition w D

def marked (w : Ω → ℝ) (Q : Ω → ℤ) (k : ℤ) (f : Finset Ω → ℝ) :=
  F.massOn w univ (fun A => flag (charge Q A = k) * f A) / F.coeff w Q univ 0

theorem read_free (w : Ω → ℝ) (Q : Ω → ℤ) (f : Finset Ω → ℝ) (k : ℤ) :
    F.read w Q (F.freeLevel w) ∅ k f = F.localMean w univ f := by
  simp only [read,freeLevel,sdiff_empty,localMean,massOn,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem free_unit (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (k : ℤ) :
    F.read w Q (F.freeLevel w) ∅ k (fun _ => 1) = 1 := by
  rw [F.read_free,localMean,F.massOn_const,mul_one,div_self (F.partition_pos hw _).ne']

theorem read_fixed (w : Ω → ℝ) (Q : Ω → ℤ) (f : Finset Ω → ℝ) (k : ℤ) :
    F.read w Q (F.fixed w Q) ∅ k f = F.marked w Q k f := by
  simp only [read,fixed,sdiff_empty,marked,massOn,div_eq_mul_inv,sum_mul,
    sub_eq_zero,eq_comm (a := k)]
  exact sum_congr rfl fun _ _ => by ring

theorem fixed_value (w : Ω → ℝ) (Q : Ω → ℤ) (k : ℤ) :
    F.read w Q (F.fixed w Q) ∅ k (fun _ => 1) =
      F.coeff w Q univ k / F.coeff w Q univ 0 := by
  simp only [read_fixed,marked,mul_one,coeff]

theorem fixed_nonneg (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (k : ℤ) : 0 ≤ F.fixed w Q k :=
  div_nonneg (flag_nonneg _) (F.coeff_nonneg hw _ _ _)

open Weighted in
theorem fixed_close (hw : ∀ p, 0 ≤ w p) {X Y : Finset Ω → ℝ} {a b v u : ℝ}
    (h : (F.law hw univ).Regular (charge Q) X Y b v a) (hl : 2*b*spread b < v)
    (hv : 1 ≤ v) (hu : 0 < u) (hu' : u^2 = v) (k : ℤ) :
    |F.read w Q (F.fixed w Q) ∅ k (fun _ => 1) - 1| ≤ (slopeCost b/u) * |(k:ℝ)| := by
  have hc := zero_lt_one.trans_le (F.coeff_zero hw Q univ)
  rw [F.fixed_value,div_sub_one hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ hu
  convert h.sector_shift hl hv hu hu' k using 1
  · rfl
  change _ = _ * (slopeCost b * F.coeff w Q univ 0)
  field_simp

end Mott.Catalogue

