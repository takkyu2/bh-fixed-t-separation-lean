module

public import Sweep.GateClosed

/-! # A comparison event uniform in the complete list of probed arcs -/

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


variable [NeZero L] {η : ℝ} {F : ℕ}

theorem opening_sound (hb : D.Built) (he : Embedded D s q₃) (hs : Crowded s J)
    (hw : width (repairedRange H r R + 1) ≤ L)
    (hm : width (shellRange H r)^3 * J ≤ M)
    (h₀ : m ≤ M) (hl : 2*scope M r ≤ L)
    (hq : Q = 2*(routeCost J (repairedRange H r R))^3)
    (hη : (Q:ℝ) ≤ η/4096 * (L:ℝ)^3)
    (ha : ∀ P, briefAt D (mesh (D.run c) P) c F →
      ∀ o, agreement D (mesh (D.run c) P) s m r R o)
    (hg : ∀ P, briefAt D (mesh (D.run c) P) c F → ordinary (D.run c) P F →
      ∀ x ∈ P, ∀ o, farBoth (s x) (s (nextPin (D.run c) P x)) H o →
        closeAgreement (reconnect D P x c) (remnant D P x c) s m r R o) :
    ¬unsafeOpening D η s Q M F c := by
  rintro ⟨P,hP,hf,hb'|hn⟩
  · exact unbroken hb rfl he hs (ha P hP) hw hm h₀ hl hq hη hb'
  apply hn
  intro x hx
  right
  rw [hq]
  exact repaired_compare (redirect_built D hb _) rfl (oneExit.opened he hx c) hs
    (hg P hP hf x hx) hw hm h₀ hl

end Mott.Wind.Resolvent
