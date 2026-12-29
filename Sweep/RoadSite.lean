module

public import Sweep.DealBand

/-! # Local matching data for two physical books, allowing different volumes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} (C : Book τ M K n m p' d)
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}

open Spatial
variable [NeZero p] [NeZero p'] {u : Site L} {v' : Site M}
  {S : Site L → Site M → Prop} {l r : ℕ}


def Coupled (S : Site L → Site M → Prop) (s : Port p n m) (w : Port p' n m) :=
  s.1 = w.1 ∧ S (B.chart.site s) (C.chart.site w) ∧ B.rank s = C.rank w

omit [NeZero p] [NeZero p'] in
theorem port_pair (hs : Pairing S) : Pairing (B.Coupled C S) := by
  rintro a b c d ⟨ht,h,hk⟩ ⟨ht',h',hk'⟩
  constructor
  · rintro rfl
    exact C.rank_unique (ht.symm.trans ht') ((hs h h').mp rfl) (hk.symm.trans hk')
  rintro rfl
  exact B.rank_unique (ht.trans ht'.symm) ((hs h h').mpr rfl) (hk.trans hk'.symm)

structure Sends (u : Site L) (l : ℕ) (S : Site L → Site M → Prop)
    (ξ : Noise L K n m) (η : Noise M K n m) : Prop where
  ports : ∀ s, separation u (B.chart.site s) ≤ l → ∃ w, B.Coupled C S s w
  out : ∀ ⦃s w⦄, B.Coupled C S s w → separation u (B.chart.site s) ≤ l →
    S (B.chart.dest s) (C.chart.dest w) ∧ B.slotKey s = C.slotKey w
  gates : ∀ i, (separation u (B.chart.site (B.left i)) ≤ l ∨
    separation u (B.chart.site (B.right i)) ≤ l) → ∃ j,
      B.Coupled C S (B.left i) (C.left j) ∧ B.Coupled C S (B.right i) (C.right j)
  seeds : ∀ ⦃x y⦄, S x y → separation u x ≤ l → ξ x = η y

structure Road (u : Site L) (v : Site M) (l : ℕ) (S : Site L → Site M → Prop)
    (ξ : Noise L K n m) (η : Noise M K n m) : Prop where
  sites : Pairing S
  dist : ∀ ⦃x y⦄, S x y → separation u x = separation v y
  forward : B.Sends C u l S ξ η
  reverse : C.Sends B v l (Flip S) η ξ

end Mott.Book
