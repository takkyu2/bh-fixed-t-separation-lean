module

public import Sweep.ReadPush

/-! # Spatial translation of the closed film law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [NeZero L] {r t h : ℝ} {f : Survey R K n m → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
open Catalogue

def translation (u : Site L) := (Equiv.addLeft u).toEmbedding

theorem advance_add (x y : Site L) (i : Axis) : ahead (x+y) i = x + ahead y i := by
  funext a
  by_cases e : a = i
  · subst a
    simp [ahead,finRotate_apply,add_assoc]
  simp [ahead,Function.update_of_ne e]

theorem translate_mass (hL : 2 ≤ L) (u : Site L) (r t h : ℝ)
    {f g : FilmBag L K n m → ℝ}
    (he : ∀ P, g (P.map (embed (translation u) K n m)) = f P) :
    (catalog (cubicGraph L) K n m).massOn (closedW (cubicRates L r) t h) univ g =
      (catalog (cubicGraph L) K n m).massOn (closedW (cubicRates L r) t h) univ f := by
  have hs := same_of_ahead (D := univ) (e := translation u)
    hL hL (fun x _ i => advance_add u x i) r
  have hw : sheet m (univ : Finset (Site L)) = univ := by ext; simp [sheet]
  have hm : (sheet m univ).map (cell (translation u) m) = univ := by
    rw [hw]
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_map]
  have ha := (film_copy _ hs.zone K n m).mass
    (w := closedW (cubicRates L r) t h) (w' := closedW (cubicRates L r) t h)
    (fun _ hp => price _ hs.small hs.large hs.rates hp t h)
    (f := f) (g := g) (fun P _ => he P)
  rw [hm,hw] at ha
  exact ha

theorem meanOn_add (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (u : Site L) (P : FilmBag L K n m) :
    meanOn hl hk cal f u (P.map (embed (translation u) K n m)) = meanOn hl hk cal f 0 P :=
  meanOn_map (translation u) (fun a => Book.point_add hl u a) hk cal f P

end Mott.Spatial
