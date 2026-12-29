module

public import Sweep.RingAction

/-! # Moving the full current to the oriented base of each bond at low frequency -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

open Wind Wind.Resolvent
variable {f : Perm X} {B P : Finset X} {z w : X}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι X)
  {c : Toss ι} {q₃ : Axis → X → ℝ}

variable {m t : ℕ} {r : ℝ}

def shiftFields (s : X → Site L) (q₃ : Axis → X → ℝ) (f : Perm X) :=
  fun i => rootField s (fun z y => -q₃ i z * probe y (atBase s (q₃ i) f z))

def lowBase (R : ℝ) (s : X → Site L) (q₃ : Axis → X → ℝ) (f : Perm X) :=
  scan R fun i k e => flow (modeR (atBase s (q₃ i) f) (q₃ i) k e) univ ^ 2

omit [NeZero L] in
theorem amplitude_cost (R : ℝ) (p : Axis → X → Site L) (q₃ : Axis → X → ℝ) :
    scan R (fun i k e => flow (modeR (p i) (q₃ i) k e) univ ^ 2) =
      ∑ i, lowPrice R (amplitude (action (p i) (q₃ i))) := by
  simp only [scan,lowPrice,div_eq_inv_mul]
  refine sum_congr rfl fun i _ => congrArg (((L^3:ℕ):ℝ)⁻¹ * ·)
    (sum_congr rfl fun k _ => ?_)
  rw [Fintype.sum_bool,Sweep.Current.norm_square]
  simp only [amplitude,action,Wind.Resolvent.flow,modeR_mul,sectionR,
    Bool.false_eq_true,↓reduceIte]

theorem shift_tests (hf : ∀ z, separation (s z) (s (f z)) ≤ 1) (i : Axis) :
    (fun v => action s (q₃ i) v - action (atBase s (q₃ i) f) (q₃ i) v) =
      tests 1 (shiftFields s q₃ f i) := by
  funext v
  rw [action,action,← sum_sub_distrib,shiftFields,root_tests]
  refine sum_congr rfl fun z _ => ?_
  have ht : separation (s z) (atBase s (q₃ i) f z) ≤ 1 := by
    rw [atBase]
    split
    · exact hf z
    simp
  have he := probe_sum ht v
  simp only [mul_assoc,← mul_sum]
  rw [show (∑ o ∈ ball (0:Site L) 1, probe (s z+o) (atBase s (q₃ i) f z) *
    (v (s z+o) - v (s z))) = _ from
    (sum_congr rfl fun o _ => mul_comm _ _).trans he]
  ring

theorem frame_base (hf : ∀ z, separation (s z) (s (f z)) ≤ 1) (q₃ : Axis → X → ℝ)
    (R : ℝ) :
    partialMass R s q₃ univ ≤ 2 * lowBase R s q₃ f +
      2 * diffPrice R 1 (shiftFields s q₃ f) := by
  rw [partialMass,tested,amplitude_cost R (fun _ => s),lowBase,
    amplitude_cost R (fun i => atBase s (q₃ i) f),diffPrice,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← shift_tests hf,amplitude_sub]
  have hh := low_add R (amplitude (action (atBase s (q₃ i) f) (q₃ i)))
    (amplitude (action s (q₃ i)) - amplitude (action (atBase s (q₃ i) f) (q₃ i)))
  rwa [add_sub_cancel] at hh

end Mott.Spatial
