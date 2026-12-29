module

public import Sweep.CoverSite

/-! # A pin-uniform lower bound on contact mass under local comparison -/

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



variable {F : ℕ} {u : α}


def covered (D : Switches ι α) (L Q : ℕ) (P : Finset α) (c : Toss ι) :=
  (L:ℝ)^3 ≤ (#P + touchMass D P c) * Q

def unsafeCover (D : Switches ι α) (L Q F : ℕ) (c : Toss ι) :=
  ∃ P, briefAt D (mesh (D.run c) P) c F ∧ ordinary (D.run c) P F ∧ ¬covered D L Q P c

def coverRisk [Fintype ι] (D : Switches ι α) (η : ℝ) (s : α → Site L) (Q m F : ℕ) :=
  (fair ι).law.event (fun c => unsafeOpening D η s Q m F c ∨ unsafeCover D L Q F c) +
    ((Fintype.card α:ℝ) + (Fintype.card α:ℝ)^2) * Real.exp (-η*F)

theorem opening_le_cover [Fintype ι] (D : Switches ι α) (η : ℝ) (s : α → Site L) (Q m F : ℕ) :
    openingRisk D η s Q m F ≤ coverRisk D η s Q m F :=
  add_le_add ((fair ι).law.event_mono fun _ _ h => Or.inl h) le_rfl

theorem coverRisk_nn [Fintype ι] (D : Switches ι α) (η : ℝ) (s : α → Site L) (Q m F : ℕ) :
    0 ≤ coverRisk D η s Q m F :=
  (openingRisk_nn D η s Q m F).trans (opening_le_cover D η s Q m F)

theorem cover_sound [NeZero L] (hb : D.Built) (he : Embedded D s q₃)
    (hw : width (repairedRange H r R + 1) ≤ L)
    (hq : Q = 2*(routeCost J (repairedRange H r R))^3)
    (ha : ∀ P, briefAt D (mesh (D.run c) P) c F →
      ∀ o, agreement D (mesh (D.run c) P) s m r R o)
    (hg : ∀ P, briefAt D (mesh (D.run c) P) c F → ordinary (D.run c) P F →
      ∀ x ∈ P, ∀ o, farBoth (s x) (s (nextPin (D.run c) P x)) H o →
        closeAgreement (reconnect D P x c) (remnant D P x c) s m r R o) :
    ¬unsafeCover D L Q F c := by
  rintro ⟨P,hP,hf,hn⟩
  apply hn
  have ht := cover_count s hw (P ∪ rims D P c) fun o =>
    cover_site hb he (ha P hP o) (fun x hx => hg P hP hf x hx o)
  have hh : width (repairedRange H r R + 1)^3 ≤ Q := by
    rw [hq,routeCost]
    exact (Nat.le_mul_of_pos_right _ (show 0 < J+3 by omega)).trans
      ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  unfold covered
  rw [← rims_size hb]
  exact_mod_cast ht.trans (Nat.mul_le_mul (card_union_le _ _) hh)

theorem covered.lower (h : covered D L Q P c) (hp : 2*(#P:ℝ)*Q ≤ (L:ℝ)^3) :
    (L:ℝ)^3 ≤ 2 * Q * touchMass D P c := by
  unfold covered at h
  linarith only [h,hp]

end Mott.Wind.Resolvent
