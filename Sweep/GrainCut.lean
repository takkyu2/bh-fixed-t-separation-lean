module

public import Sweep.GrainRamp

/-! # Continuous bounds with the inclusive physical length convention -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


open Length (ramp ramp_cont ramp_unit below above)

theorem macro_zero (v g : ℝ) (i : Axis) (L : ℕ) : macroI v g 0 i L = I v g i L := by
  simp only [macroI,macroPart,selected,zero_mul,Nat.cast_nonneg,sq_nonneg,and_self,ite_true,I]

variable (hv : 0 ≤ v) (hg : 0 ≤ g)
include hv hg

theorem start (i : Axis) (L : ℕ) :
    macroI v g ρ i L ≤ I v g i L := by
  refine hasSum_le (fun n => ?_) (Kernel.macro_sum hv hg _ _ _) (Kernel.energy_sum hv hg _ _)
  exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
    (Kernel.macro_bounds _ _ _ _).2 (mass_nonneg hv hg _)

theorem lower (hL : 0 < L) (hab : a < b) (h : ρ ≤ a) (i : Axis) :
    test v g (ramp a b) i L ≤ macroI v g ρ i L := by
  refine hasSum_le (fun n => ?_) (series hv hg (ramp_cont a b) _ _) (Kernel.macro_sum hv hg _ _ _)
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun C _ => ?_) (mass_nonneg hv hg z)
  split
  · exact mul_le_of_le_one_left (sq_nonneg _) (ramp_unit ..).2
  next hz =>
    have hl : Length.part C ≤ a := by
      refine le_trans ?_ h
      unfold Length.part
      apply (div_le_iff₀ (by positivity)).mpr
      exact le_of_not_ge fun hh => hz ⟨hh,sq_nonneg _⟩
    rw [below hab hl,zero_mul]

theorem upper (hL : 0 < L) (hab : a < b) (h : b ≤ ρ) (i : Axis) :
    macroI v g ρ i L ≤ test v g (ramp a b) i L := by
  refine hasSum_le (fun n => ?_) (Kernel.macro_sum hv hg _ _ _) (series hv hg (ramp_cont a b) _ _)
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun C _ => ?_) (mass_nonneg hv hg z)
  split
  next hz =>
    have hl : b ≤ Length.part C := h.trans ((le_div_iff₀ (by positivity : 0 < ((L^3:ℕ):ℝ))).mpr hz.1)
    rw [above hab hl,one_mul]
  exact mul_nonneg (ramp_unit ..).1 (sq_nonneg _)

end Sweep.Grains
