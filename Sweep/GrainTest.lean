module

public import Sweep.MintLimit
public import Sweep.MacroSum

/-! # Absolute summability and comparison for joint length and winding tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


def piece (i : Axis) (φ : ℝ → ℝ) (h : History L n) :=
  ∑ C ∈ cycles h.1, φ (Length.part C) * (WC h.2.2 i C:ℝ)^2

theorem piece_bound (hφ : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ ε) (i : Axis) (h : History L n) :
    |piece i φ h| ≤ ε * Kernel.energy i h := by
  rw [Kernel.energy,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg (WC h.2.2 i C:ℝ))]
  exact mul_le_mul_of_nonneg_right (hφ _ (Length.part_unit C)) (sq_nonneg _)

variable (hv : 0 ≤ v) (hg : 0 ≤ g)
include hv hg

theorem estimate (hφ : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ ε) (i : Axis) (L n : ℕ) :
    ‖block v g (L:=L) (fun _ => piece i φ) n‖ ≤
      ε * block v g (L:=L) (fun _ => Kernel.energy i) n := by
  rw [Real.norm_eq_abs,block,block,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  rw [abs_mul,abs_of_nonneg (mass_nonneg hv hg _),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (piece_bound hφ i h) (mass_nonneg hv hg _)

theorem series (hc : Continuous φ) (i : Axis) (L : ℕ) :
    HasSum (block v g (L:=L) (fun _ => piece i φ)) (test v g φ i L) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.abs.continuousOn
  exact (Summable.of_norm_bounded ((Kernel.energy_sum hv hg i L).summable.mul_left |φ x|)
    (estimate hv hg (fun y hy => hx hy) i L)).hasSum

theorem plus (hc : Continuous φ) (hd : Continuous ψ) (i : Axis) (L : ℕ) :
    test v g (fun x => φ x + ψ x) i L = test v g φ i L + test v g ψ i L := by
  refine (series hv hg (hc.add hd) i L).unique ?_
  convert (series hv hg hc i L).add (series hv hg hd i L) using 1
  ext n
  simp only [block,piece,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

theorem scale (hc : Continuous φ) (a : ℝ) (i : Axis) (L : ℕ) :
    test v g (fun x => a * φ x) i L = a * test v g φ i L := by
  refine (series hv hg (continuous_const.mul hc) i L).unique ?_
  convert (series hv hg hc i L).mul_left a using 1
  ext n
  simp only [block,piece,Pi.mul_apply,mul_assoc,mul_sum,mul_left_comm a]

theorem close (hc : Continuous φ) (hd : Continuous ψ)
    (hb : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ x - ψ x| ≤ ε) (i : Axis) (L : ℕ) :
    |test v g φ i L - test v g ψ i L| ≤ ε * I v g i L := by
  have he := series hv hg (hc.sub hd) i L
  have ha := (series hv hg hc i L).sub (series hv hg hd i L)
  have hz : test v g (fun x => φ x - ψ x) i L = test v g φ i L - test v g ψ i L := by
    refine he.unique ?_
    convert ha using 1
    ext n
    simp only [block,piece,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]
  rw [← hz]
  have h := estimate hv hg hb i L
  simp only [Real.norm_eq_abs,abs_le] at h
  rw [abs_le]
  exact ⟨hasSum_le (fun n => (h n).1) (((Kernel.energy_sum hv hg i L).mul_left _).neg) he,
    hasSum_le (fun n => (h n).2) he ((Kernel.energy_sum hv hg i L).mul_left _)⟩

end Sweep.Grains
