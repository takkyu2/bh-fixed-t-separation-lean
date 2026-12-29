module

public import Sweep.CylinderDark

/-! # Probability of deep defects in the stack of switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable [Fintype ι] [NeZero m] (h : Duplex B₀ B₁ e ℓ A₀ C S ε P)

def Different (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop) :=
  ∀ i j, i ≠ j → ∀ X, ℓ.useful (A₀ i) X → ∀ Y, ℓ.useful (A₀ j) Y →
    ∀ a, ((B₀.atlas i).pick X).sees a → ¬((B₀.atlas j).pick Y).sees a

def FailureTest (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι) (j : Fin m) :=
  (B₀.atlas j).strip_fitTest ℓ (ℓ.useful (A₀ j)) P c

def controls (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (c : Toss ι) :=
  Cylinder.pad (fun j => (B₀.atlas j).rowTest ℓ (ℓ.useful (A₀ j)) c)

include h
theorem Duplex.rows (hd : B₀.Different ℓ A₀) (hs : Cylinder.Apart m V) :
    (fair ι).law.event (absent (B₀.controls ℓ A₀) V) ≤ (ε^32768)^V.card := by
  let j := fun X : Node => (X.1 : Fin m)
  have hj (X : Node) (hX : X ∈ V) : (j X).val = X.1 := by
    rw [show (j X).val = _ from Fin.val_natCast X.1 m,Nat.mod_eq_of_lt (hs.range X hX)]
  have hf (X : Node) (hX : X ∈ V) (c) :
      B₀.controls ℓ A₀ c X ↔ (B₀.atlas (j X)).rowTest ℓ (ℓ.useful (A₀ (j X))) c X.2 :=
    ⟨fun he => he _ (hj X hX),fun he i hi => by rwa [show i = j X from Fin.ext (hi.trans (hj X hX).symm)]⟩
  by_cases hx : ∀ X ∈ V, ℓ.useful (A₀ (j X)) X.2
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX ((hf _ hX c).mpr fun h₀ => (hn h₀).elim))]
    positivity
  refine le_trans ?_ ((fair ι).independent_upper
    (S := fun X => ((B₀.atlas (j X)).pick X.2).sees)
    (A := fun X c => ¬ (B₀.atlas (j X)).works ℓ X.2 c) (I := V)
    (fun _ _ => works_local _ _ _) ?_
    (fun X hX => (h.front _).forward _ (hx _ hX)))
  · exact Weighted.event_mono _ fun c _ he X hX ht => he X hX ((hf _ hX c).mpr fun _ => ht)
  intro X hX Y hY hne
  by_cases he : j X = j Y
  swap
  · exact hd _ _ he _ (hx _ hX) _ (hx _ hY)
  have hu : X.1 = Y.1 := (hj X hX).symm.trans ((congrArg Fin.val he).trans (hj Y hY))
  have hw := hx _ hX
  rw [he] at hw ⊢
  exact (h.front _).disjoint _ hw _ (hx _ hY)
    (hs.spatial X.1 X.2 (Cylinder.mem_column.mpr hX) Y.2
      (Cylinder.mem_column.mpr (by rw [hu]; exact hY)) (fun ha => hne (Prod.ext hu ha)))

theorem Duplex.rare (hd : B₀.Different ℓ A₀) :
    Scarcity ℓ.b ℓ.n 1 (fair ι).law (fun c => Cylinder.pad (B₀.FailureTest ℓ A₀ P c)) 1 (ε^3) := by
  have hc := h.costs
  have hh := hc.small
  apply from_apart ℓ.base_pos zero_le_one hc.positive (by linarith) hc.forks
  intro U hv hs
  rw [one_mul]
  refine Cylinder.two_causes hc.positive (by linarith)
    (fun _ hu => h.rows hd (hs.mono hu))
    (fun _ hu => h.dark (hv.mono hu) (hs.mono hu)) ?_
  intro c _ X _ hr ht j he ha i hi
  exact ⟨(h.front j).sound _ ha,ht j he ha i hi,hr j he ha i⟩

end Stack
end Atlas
end Mott
