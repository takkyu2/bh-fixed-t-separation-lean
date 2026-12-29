module

public import Sweep.BypassChart

/-! # Using the same enlarged comparison budget before opening a strand -/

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

theorem unbroken (hb : D.Built) (hc : mesh (D.run c) P = B)
    (he : Embedded D s q₃) (hs : Crowded s J) (ha : ∀ o, agreement D B s m r R o)
    (hw : width (repairedRange H r R + 1) ≤ L)
    (hm : width (shellRange H r)^3 * J ≤ M)
    (h₀ : m ≤ M) (hl : 2*scope M r ≤ L)
    (hq : Q = 2*(routeCost J (repairedRange H r R))^3)
    (hη : (Q:ℝ) ≤ η * (L:ℝ)^3) :
    ¬ outlier D η s Q M c B := by
  have h₁ : ∀ o, farBoth (0 : Site L) 0 H o → closeAgreement D B s m r R o := by
    intro o _
    obtain ⟨x,hx,ht,hf⟩ := ha o
    exact ⟨x,hx,ht,fun y hy hd f hg => hf y hy hd f fun w z hz hu ht =>
      hg w z hz hu ht (he.1 _ _)⟩
  have h₂ : oneExit D B s := ⟨(ha 0).choose,fun w z _ _ _ => he.1 w z⟩
  obtain ⟨b,hb'⟩ := repaired_compare hb hc h₂ hs h₁ hw hm h₀ hl
  rw [← hq] at hb'
  rintro ⟨_,hn⟩
  refine hn ⟨?_,b,hb'⟩
  have ht := chamber_count D hb'
  have hL : 0 < L := NeZero.pos _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^3)
  rw [mul_one,mul_left_comm]
  rw [← mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_right hη (by positivity))

end Mott.Wind.Resolvent
