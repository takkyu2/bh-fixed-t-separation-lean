module

public import Sweep.LocalEstimate

/-! # Distributing the mean charge of a gas over the cells of the supporting pieces -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

def share (Q : Ω → ℤ) (x : V) (p : Ω) :=
  if x ∈ F.supp p then (Q p : ℝ)/F.size p else 0

def atCell (Q : Ω → ℤ) (x : V) (A : Finset Ω) := ∑ p ∈ A, F.share Q x p

def vacuum (w : Ω → ℝ) (p : Ω) :=
  F.partition w (univ \ F.ban p) / F.partition w univ

theorem cell_sum (w : Ω → ℝ) (Q : Ω → ℤ) (D : Finset V) :
    ∑ x, F.localMean w D (F.atCell Q x) = F.mean w (fun p => (Q p:ℝ)) D := by
  unfold localMean mean
  rw [← sum_div]
  unfold massOn
  rw [sum_comm]
  refine congrArg (· / F.partition w D) (sum_congr rfl fun A hA => ?_)
  rw [← mul_sum]
  refine congrArg ((∏ p ∈ A, w p) * ·) ?_
  simp only [atCell]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hs := (F.mem_objects.mp ((F.mem_bags.mp hA).1 hp)).2.1
  have hh : 0 < F.size p := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [show (∑ x, F.share Q x p) = F.size p * ((Q p:ℝ)/F.size p) by
    simp [share,size],mul_div_cancel₀ _ hh.ne']

theorem cell_formula (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (x : V) :
    F.localMean w univ (F.atCell Q x) =
      ∑ p ∈ F.hits univ x, w p * F.vacuum w p * ((Q p:ℝ)/F.size p) := by
  rw [hits,sum_filter]
  change F.mean w (F.share Q x) univ = _
  apply mul_left_cancel₀ (F.partition_pos hw univ).ne'
  rw [F.mean_formula hw,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : x ∈ F.supp p
  · rw [share,ite_eq_left h,ite_eq_left h,vacuum]
    have := F.partition_pos hw univ
    field_simp
  simp [share,h]

theorem vacuum_mem (hw : ∀ p, 0 ≤ w p) (p : Ω) : F.vacuum w p ∈ Set.Icc (0:ℝ) 1 := by
  have h := F.partition_pos hw univ
  exact ⟨div_nonneg (F.partition_pos hw _).le h.le,(div_le_one h).mpr
    (F.partition_mono hw sdiff_subset)⟩

theorem free_vacuum (w : Ω → ℝ) (Q : Ω → ℤ) (p : Ω) :
    F.read w Q (F.freeLevel w) (F.ban p) 0 (fun _ => 1) = F.vacuum w p := by
  simp only [read,freeLevel,mul_one,massOn_const,vacuum,div_eq_mul_inv]

end Mott.Catalogue

