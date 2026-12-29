module

public import Sweep.SpotChoose

/-! # Controlling the mean reading while discarding the exceptional samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}

open Patch Wind.Resolvent
variable {M : ℕ} [NeZero M] {H : Ω → Site L → ℕ} {f : Ω → Site L → ℝ}


theorem read_center {g a : Ω → ℝ} {i : Axis}
    (hp : P.total ≤ 1) (hb : b ≤ L) (hd : 0 ≤ δ)
    (ha : ∀ x ∈ P.dom, (A x).sound)
    (hr : ∀ x ∈ P.dom, routes (A x).K (A x).s (H x))
    (he : P.event (fun x => ¬(A x).clean (H x) u b h δ T) ≤ ε)
    (hg : P.loses g ε c)
    (hu : ∀ x ∈ P.dom, g x = (A x).response i b u)
    (hf : ∀ x ∈ P.dom, 0 ≤ a x)
    (hv : ∀ x ∈ P.dom, ∀ y, nearest (A x).s ((A x).o+u) y →
      separation ((A x).o+u) ((A x).s y) ≤ h →
      |(A x).localLine i b u| * |(A x).V y - (A x).F u| ≤ a x)
    (hl : P.eval a ≤ z) :
    |P.eval g| ≤ c + (h*travel b h δ + z) := by
  have h₀ : 0 ≤ h * travel b h δ := by unfold travel; positivity
  refine (hg.abs_eval he (u:=fun x => h*travel b h δ + a x)
    (fun x hx => add_nonneg h₀ (hf x hx)) ?_).trans ?_
  · intro x hx hh
    rw [hu x hx]
    obtain ⟨y,hy⟩ := exists_nearest (hr x hx) ((A x).o+u)
    have hc := (not_not.mp hh).1 u (show separation u u ≤ 9*b by simp)
    obtain ⟨j,hj,⟨q,hq⟩,_⟩ := (hr x hx ((A x).o+u)).2.2.2
    have ht := (hy q).trans (hq.trans (hj.trans ((Nat.le_add_right _ _).trans hc)))
    exact ((A x).response_small (ha x hx) (hr x hx) hd (not_not.mp hh) hy i hb).trans
      (add_le_add le_rfl (hv x hx y hy ht))
  rw [eval_add,eval_const]
  exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_right h₀ hp) hl)

end Mott.Spatial
