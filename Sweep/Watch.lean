module

public import Sweep.Clearance
public import Sweep.CylinderRare
public import Mott.Bright

/-! # Watched cuts of the stacked spatial and temporal circuit -/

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

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


def homeAt (B₀ : Stack ι (Fin m) p N M H) (z : Port p N M) :=
  (B₀.atlas (B₀.tag z.2)).loc z

def region (B₀ : Stack ι (Fin m) p N M H) (z : Port p N M) :=
  parent H (B₀.homeAt z)

def node (B₀ : Stack ι (Fin m) p N M H) (z : Port p N M) : Node :=
  ((B₀.tag z.2).val,B₀.region z)

def observed (ℓ : Layout H) (A : Point → Prop) (Q : Point → Prop) :=
  (∀ X, Q X → X ∈ ℓ.blocks) ∧ ∀ X Y, Q X → ¬Q Y → Near 1 X Y →
    ℓ.useful A X ∧ ℓ.useful A Y

structure Passage (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop) : Prop where
  clock : ∀ z v, B₀.machine.Leads z v →
    Within m 1 (B₀.node z) ((B₀.tag v.2).val,B₀.region z)
  listed : ∀ z, ℓ.useful (A₀ (B₀.tag z.2)) (B₀.region z) →
    z.2 = (B₀.atlas (B₀.tag z.2)).name (B₀.homeAt z)
  barrier : ∀ z v, B₀.machine.Leads z v → ∀ Q : Point → Prop,
    observed ℓ (A₀ (B₀.tag z.2)) Q → ¬(Q (B₀.region z) ↔ Q (B₀.region v)) →
      Near 1 (B₀.region z) (B₀.region v)

def openAt (B₀ : Stack ι (Fin m) p N M H) (G₀ : ℕ → Node → Prop)
    (f : Port p N M → ℝ) (h : ℝ) (x : Node) :=
  SafeAt m 1 15 (G₀ 0) x →
    ∃ z, Within m 1 x (B₀.node z) ∧ h ≤ f z

def Grounded (ℓ : Layout H) (A₀ : Fin m → Point → Prop) (G₀ : ℕ → Node → Prop) :=
  ∀ (j : Fin m) X, G₀ 0 (j.val,X) → ℓ.useful (A₀ j) X

theorem spatial (j : Fin m) (ha : Near k x y) :
    Within m k (j.val,x) (j.val,y) := by
  refine ⟨j.isLt,j.isLt,ha,Or.inl ?_⟩
  simp

theorem safe_cell (hs : SafeAt m 1 15 (G₀ 0) o)
    (hg : Grounded ℓ A₀ G₀) (h : Within m R o (j.val,x)) (hr : R ≤ 15) :
    ℓ.useful (A₀ j) x :=
  hg j x (by simpa only [up_one] using hs _ (h.mono hr))

theorem Passage.arrival (hf : B₀.Passage ℓ A₀) (hg : Grounded ℓ A₀ G₀)
    (hl : B₀.machine.Leads z v)
    (hs : SafeAt m 1 15 (G₀ 0) o) (ho : Within m R o (B₀.node v)) (hr : R+2 ≤ 15) :
    Within m 1 (B₀.node z) (B₀.node v) := by
  have ht := hf.clock z v hl
  let j := B₀.tag z.2
  have hh : Within m 1 (B₀.node v) (j.val,B₀.region v) :=
    ⟨(B₀.tag v.2).isLt,j.isLt,Near.refl _ _,ht.symm.time⟩
  refine ⟨ht.left,ht.right,?_,ht.time⟩
  rcases eq_or_ne (B₀.region z) (B₀.region v) with he|he
  · change Near 1 (B₀.region z) (B₀.region v)
    rw [he]; exact Near.refl _ _
  have hu := ho.trans hh
  have ha := safe_cell hs hg hu (by omega)
  refine hf.barrier z v hl (fun Y => Y = B₀.region v) ?_ (fun hh => he (hh.mpr rfl))
  refine ⟨fun X hx => hx.symm ▸ ha.1,?_⟩
  intro X Y hx _ hY
  subst X
  exact ⟨ha,safe_cell hs hg (hu.trans (spatial j hY)) (by omega)⟩

end Stack
end Atlas
end Mott
