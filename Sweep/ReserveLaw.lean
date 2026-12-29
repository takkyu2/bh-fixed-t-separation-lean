module

public import Sweep.ReserveCost
public import Mott.Uniform

/-! # Normalized laws of the gas and its zero charge sector -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  {F : Catalogue V Ω} {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A R : Finset Ω} {p : Ω} {x : V}
  {f : Finset Ω → ℝ} {b d v a C : ℝ}

variable (F : Catalogue V Ω)

def grandLaw (hw : ∀ p, 0 ≤ w p) (D : Finset V) := (F.law hw D).unit

omit [Fintype V] in
theorem grand_eval (hw : ∀ p, 0 ≤ w p) (D : Finset V) (f : Finset Ω → ℝ) :
    (F.grandLaw hw D).eval f = F.localMean w D f :=
  Weighted.unit_eval _ _

omit [Fintype V] in
theorem grand_total (hw : ∀ p, 0 ≤ w p) (D : Finset V) :
    (F.grandLaw hw D).total = 1 :=
  Weighted.unit_total _ (F.partition_pos hw D)

def zeroLaw (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) : Weighted (Finset Ω) where
  dom := F.bags univ
  w A := (∏ p ∈ A, w p) * flag (charge Q A = 0) / F.coeff w Q univ 0
  nonneg _ _ := div_nonneg (mul_nonneg (prod_nonneg fun _ _ => hw _)
    (flag_nonneg _)) (F.coeff_nonneg hw _ _ _)

theorem zero_eval (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (f : Finset Ω → ℝ) :
    (F.zeroLaw hw Q).eval f = F.marked w Q 0 f := by
  simp only [Weighted.eval,zeroLaw,div_mul_eq_mul_div,← sum_div,marked,massOn,mul_assoc]

theorem zero_total (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) :
    (F.zeroLaw hw Q).total = 1 := by
  rw [← one_mul (F.zeroLaw hw Q).total,← Weighted.eval_const,F.zero_eval]
  simp only [marked,mul_one]
  exact div_self (zero_lt_one.trans_le (F.coeff_zero hw Q univ)).ne'

variable {F}

omit [Fintype V] [Fintype Ω] [DecidableEq Ω] in
theorem Local.mul {g : Finset Ω → ℝ} (hf : F.Local T f) (hg : F.Local S g) :
    F.Local (T ∪ S) (fun Z => f Z * g Z) := by
  refine ⟨fun A => ⟨mul_nonneg (hf.1 A).1 (hg.1 A).1,
    (mul_le_mul (hf.1 A).2 (hg.1 A).2 (hg.1 A).1 zero_le_one).trans_eq (one_mul _)⟩,?_⟩
  intro A B h
  refine congrArg₂ (· * ·) (hf.2 A B ?_) (hg.2 A B ?_)
  · exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_left _ hv,he⟩
  exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_right _ hv,he⟩

omit [Fintype V] [Fintype Ω] [DecidableEq Ω] [DecidableEq V] in
theorem Local.average {I : Type} (P : Weighted I) (hp : P.total = 1)
    {g : I → Finset Ω → ℝ} (hf : ∀ i ∈ P.dom, F.Local T (g i)) :
    F.Local T (fun Z => P.eval fun i => g i Z) :=
  ⟨fun A => ⟨P.eval_nonneg fun i hi => ((hf i hi).1 A).1,
    P.eval_upper hp fun i hi => ((hf i hi).1 A).2⟩,
    fun A B he => P.eval_congr fun i hi => (hf i hi).2 A B he⟩

end Mott.Catalogue
