module

public import Sweep.DyeEqual
public import Sweep.OrbitBack
public import Sweep.LiveComponent

/-! # An observed boundary enclosing any interior point -/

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

variable {f : Port p N M → ℝ} {o w : Node}


variable (ha : B₀.planted ℓ A₀ P c)
include ha

theorem planted.bounded (hx : ample ℓ o.2)
    (hg : ∀ u, B₀.shelteredAt ℓ A₀ P c u → ∀ z, Within m 1 u (B₀.node z) → ¬ 1 ≤ f z)
    (hh : Walk m (B₀.openAt (B₀.fullTree ℓ A₀ P c) f 1) o w) :
    Near (16*ℓ.b^ℓ.n) o.2 w.2 := by
  by_contra hn
  obtain ⟨u,hu,_,hs⟩ := ha.meet hx hh hn
  obtain ⟨z,hz,hf⟩ := hu hs
  exact hg u hs z hz hf

theorem planted.fence (hx : ample ℓ x) (j : Fin m) :
    ∃ Q, observed ℓ (A₀ j) Q ∧ Q x ∧ ∀ y, Q y → Near (16*ℓ.b^ℓ.n) x y := by
  let U := B₀.openAt (B₀.fullTree ℓ A₀ P c) (fun _ => 0) 1
  have hh (w) (hw : Walk m U (j.val,x) w) : Near (16*ℓ.b^ℓ.n) x w.2 :=
    ha.bounded hx (fun _ _ _ _ => not_le.mpr zero_lt_one) hw
  refine ⟨_,Walk_boundary (B₀ := B₀) (f := fun _ => 0) (h := 1) (o := (j.val,x))
    tree_base (fun u hu => hx _ ((hh u hu).mono (by omega))) j,.start j.isLt,fun y hy => hh _ hy⟩

omit ha in
theorem gate_walk {i : ι} (hz : InputOf B₀.machine i z) (hv : InputOf B₀.machine i v) :
    B₀.machine.Leads z (B₀.machine.run c v) := by
  obtain ⟨_,_,h⟩ := B₀.clock.pair i
  rcases hv with rfl|rfl
  · rw [h.left]
    split
    · rcases hz with rfl|rfl
      · exact h.leads.2.1
      · exact h.leads.2.2
    · rcases hz with rfl|rfl
      · exact h.leads.1.1
      · exact h.leads.1.2
  rw [h.right]
  split
  · rcases hz with rfl|rfl
    · exact h.leads.1.1
    · exact h.leads.1.2
  · rcases hz with rfl|rfl
    · exact h.leads.2.1
    · exact h.leads.2.2

end Stack
end Atlas
end Mott
