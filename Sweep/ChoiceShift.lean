module

public import Sweep.ChoiceBlock

/-! # Recentering a nested record by an arbitrary torus displacement -/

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

theorem inner_map (h₁ : width k ≤ L) (h₂ : width R ≤ L)
    (hu : separation 0 u + k ≤ R) :
    ∃ g : Disk k → Disk R, ∀ y, ∀ a, pointAt h₂ y (g a) = pointAt h₁ (y+u) a := by
  have hh (x : Disk k) : ∃ a, pointAt h₂ 0 a = pointAt h₁ u x :=
    point_onto _ ((sep_triangle _ u _).trans ((Nat.add_le_add_left
      (point_bound h₁ u x) _).trans hu))
  choose g hg using hh
  refine ⟨g,fun y a => ?_⟩
  rw [← Book.point_add h₂, hg,← Book.point_add h₁,← Book.point_add h₁ (y+u),add_assoc]

omit [DecidableEq τ] in
theorem nested_record (h₁ : width k ≤ L) (h₂ : width R ≤ L) (hu : separation 0 u + k ≤ R) :
    refines (fun x : Root τ L K n m d => record h₂ x) (fun x => record h₁ (slid u x)) := by
  obtain ⟨g,hg⟩ := inner_map h₁ h₂ hu
  have he (x : Root τ L K n m d) : restrict g (record h₂ x) = record h₁ (slid u x) := by
    apply Spatial.Survey.ext <;> simp only [record,Book.recordAt,restrict,survey,slid,hg]
  intro x y h
  exact (he x).symm.trans ((congrArg (restrict g) h).trans (he y))

omit [DecidableEq τ] in
theorem nested (h₁ : width k ≤ L) (h₂ : width R ≤ L) (hk : k ≤ R) :
    refines (fun x : Root τ L K n m d => record h₂ x) (record h₁) := by
  simpa only [slid,add_zero,Prod.mk.eta] using nested_record
    (τ:=τ) (K:=K) (n:=n) (m:=m) (d:=d) (u:=0) h₁ h₂ (by simpa)

end Mott.Scene.Trial
