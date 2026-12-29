module

public import Sweep.FilmEnergy

/-! # A path comparison in a specified neighborhood at every spatial point -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}


variable [NeZero L] {η : ℝ}

def closeGrid (D : Switches ι α) (s : α → Site L) (Q M : ℕ) (B : Finset α) :=
  ∃ r R : ℕ, r ≤ Q ∧ R ≤ Q ∧ ∀ o, agreement D B s M r R o

def loose (D : Switches ι α) (s : α → Site L) (Q M F : ℕ) (c : Toss ι) :=
  ∃ P, briefAt D (mesh (D.run c) P) c F ∧ ¬closeGrid D s Q M (mesh (D.run c) P)

def tileRisk [Fintype ι] (D : Switches ι α) (η : ℝ) (s : α → Site L) (Q M F : ℕ) :=
  (fair ι).law.event (fun c => unsafeOpening D η s Q M F c ∨ loose D s Q M F c) +
    ((Fintype.card α:ℝ) + (Fintype.card α:ℝ)^2) * Real.exp (-η*F)

theorem connected_grid (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : Embedded D s q₃) (hs : Crowded s J) (ha : ∀ o, agreement D B s m r R o)
    (hw : width (repairedRange H r R + 1) ≤ L)
    (hm : width (shellRange H r)^3 * J ≤ M)
    (h₀ : m ≤ M) (hl : 2*scope M r ≤ L)
    (hq : Q = 2*(routeCost J (repairedRange H r R))^3)
    : closeGrid D s Q M B := by
  have h₁ : ∀ o, farBoth (0 : Site L) 0 H o → closeAgreement D B s m r R o := by
    intro o _
    obtain ⟨x,hx,ht,hf⟩ := ha o
    exact ⟨x,hx,ht,fun y hy hd f hg => hf y hy hd f fun w z hz hu ht =>
      hg w z hz hu ht (he.1 _ _)⟩
  have h₂ : oneExit D B s := ⟨(ha 0).choose,fun w z _ _ _ => he.1 w z⟩
  have h₃ : width (shellRange H r) ≤ L := by unfold width repairedRange at *; omega
  have h₄ : offsetRange H r ≤ repairedRange H r R := by
    unfold repairedRange shellRange reserve; omega
  have h₅ : repairedRange H r R ≤ Q := by
    have ht : width (repairedRange H r R + 1) ≤ routeCost J (repairedRange H r R) :=
      (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hp := Nat.le_self_pow (by decide : 3 ≠ 0) (routeCost J (repairedRange H r R))
    unfold width at ht
    omega
  refine ⟨_,_,h₄.trans h₅,h₅,?_⟩
  intro o
  obtain ⟨x,hx,ht,hf⟩ := repair hb hc h₂ hs h₁ h₃ hm h₀ hl o
  exact ⟨x,hx,ht,fun y hy hd f hg => hf y hy hd f fun w z hz hu ht _ => hg w z hz hu ht⟩

end Mott.Wind.Resolvent
