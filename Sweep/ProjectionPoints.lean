module

public import Sweep.ProjectionEnds

/-! # A single monotone bounded score for all three spatial directions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


def keepSlope (B : ℝ) (F : Root τ L K n m d → ℝ) (i : Axis) (x : Root τ L K n m d) :=
  if |north F i x| ≤ B then north F i x else 0

def points (B : ℝ) (F : Root τ L K n m d → ℝ) (k : ℕ) :=
  if hk : width k ≤ L then
    ∑ i, (P.root n).score (record hk) (keepSlope B F i)
  else 0

omit [DecidableEq τ] in
theorem keepSlope_bound (F : Root τ L K n m d → ℝ) (hB : 0 ≤ B) (i : Axis)
    (x : Root τ L K n m d) : |keepSlope B F i x| ≤ B := by
  rw [keepSlope]
  split
  · assumption
  rwa [abs_zero]

omit [DecidableEq τ] in
theorem points_range (F : Root τ L K n m d → ℝ) (hB : 0 ≤ B) (k : ℕ) :
    P.points B F k ∈ Set.Icc 0 (3*B^2) := by
  rw [points]
  split
  · rename_i hk
    have hh (i : Axis) := score_range (record hk) (P.normal n) hB
      (fun x _ => keepSlope_bound F hB i x)
    exact ⟨sum_nonneg fun i _ => (hh i).1,
      (sum_le_sum fun i _ => (hh i).2).trans_eq (by simp [Axis])⟩
  exact ⟨le_rfl,by positivity⟩

omit [DecidableEq τ] in
theorem points_step (B : ℝ) (F : Root τ L K n m d → ℝ) (h₁ : width k ≤ L)
    (h₂ : width D ≤ L) (hk : k ≤ D) (i : Axis) :
    (P.root n).score (record h₂) (keepSlope B F i) -
      (P.root n).score (record h₁) (keepSlope B F i) ≤ P.points B F D - P.points B F k := by
  rw [points,points,dite_eq_left h₁,dite_eq_left h₂,← sum_sub_distrib]
  exact single_le_sum (fun i _ => sub_nonneg.mpr (score_mono (P.root n) (keepSlope B F i) (nested h₁ h₂ hk))) (mem_univ i)

omit [DecidableEq τ] in
theorem points_mono (B : ℝ) (F : Root τ L K n m d → ℝ) (h₂ : width D ≤ L)
    (hk : k ≤ D) : P.points B F k ≤ P.points B F D := by
  have h₁ := (width_le hk).trans h₂
  exact sub_nonneg.mp ((sub_nonneg.mpr (score_mono (P.root n) (keepSlope B F 0) (nested h₁ h₂ hk))).trans
    (P.points_step B F h₁ h₂ hk 0))

end Mott.Scene.Trial
