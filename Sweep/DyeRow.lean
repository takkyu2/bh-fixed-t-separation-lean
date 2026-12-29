module

public import Sweep.DyeClock

/-! # Safe strips in an arbitrary interior neighbourhood -/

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


def ample (ℓ : Layout H) (x : Point) :=
  ∀ y, Near (40 * ℓ.b^ℓ.n) x y → y ∈ ℓ.blocks

theorem full_cell (ht : m ≤ ℓ.b^ℓ.n) (hc : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀))
    {w : Node} (hw : w.1 < m) (he : w.2 ∈ ℓ.blocks) :
    Cylinder.chain ℓ.b ℓ.d ℓ.o (Cylinder.pad A₀) ℓ.n (up (ℓ.b^ℓ.n) w) := by
  rw [up,Nat.div_eq_of_lt (hw.trans_le ht)]
  exact hc.chain ℓ.base_pos ht le_rfl ℓ.height (tiles_up ℓ.base_pos ℓ.height he)

variable (ha : B₀.planted ℓ A₀ P c)
include ha

theorem planted.meet {U : Node → Prop} (hx : ample ℓ o.2)
    (hh : Walk m U o w) (hn : ¬Near (16*ℓ.b^ℓ.n) o.2 w.2) :
    ∃ u, U u ∧ Near (30*ℓ.b^ℓ.n) o.2 u.2 ∧ B₀.shelteredAt ℓ A₀ P c u := by
  obtain ⟨_,_,_,_,ht,h₁,h₂⟩ := ha
  obtain ⟨z,hz,hq,hn'⟩ := hh.out hn
  have hb := ℓ.base_pos
  have hp : 0 < ℓ.b^ℓ.n := by positivity
  have hd : SafeAt m (ℓ.b^ℓ.n) (16*ℓ.b^ℓ.n) (B₀.fullTree ℓ A₀ P c ℓ.n) z := by
    intro y hy
    have he := hx _ ((hq.trans hy.space).mono (by omega))
    exact ⟨full_cell ht h₁ hy.right he,full_cell ht h₂ hy.right he⟩
  have hg : Layers ℓ.b ℓ.d (B₀.fullTree ℓ A₀ P c) := layers_joined ℓ.base_pos _ _ _ _
  obtain ⟨u,hu,hu',hs⟩ := hg.visit (wide ℓ)
    (Q := fun u => U u ∧ B₀.shelteredAt ℓ A₀ P c u)
    (fun u hu hv => ⟨u,Near.refl _ _,hu,hv⟩) ℓ.height hz (fun h => hn' h.space) hd
  exact ⟨u,hu',(hq.trans hu).mono (by omega),hs⟩

theorem planted.on_strip (hx : ample ℓ x) (j : Fin m) :
    ∃ o, o.1 = j.val ∧ Near (30*ℓ.b^ℓ.n) x o.2 ∧ B₀.shelteredAt ℓ A₀ P c o := by
  refine ha.meet (o := (j.val,x)) hx (axis_ray j x (16*ℓ.b^ℓ.n+1)) ?_
  intro hu
  have h : x 0 + (16*ℓ.b^ℓ.n+1) ≤ x 0 + 16*ℓ.b^ℓ.n := (hu 0).2
  omega

theorem planted.found (hx : ample ℓ x) (j : Fin m) :
    ∃ z, Live (B₀.machine.run c) P z ∧ Near (31*ℓ.b^ℓ.n) x (B₀.region z) ∧
    ∃ o, B₀.shelteredAt ℓ A₀ P c o ∧ Within m 1 o (B₀.node z) := by
  obtain ⟨o,ho,hn,hs⟩ := ha.on_strip hx j
  have hm := ha.2.2.2.1
  have hf : B₀.painted ℓ P c (fun _ => 0) := by
    intro z _ _
    exact ⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩
  have hi : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
  obtain ⟨z,hz,hl,_⟩ := ha.sample hf hs ho hi
  have h := pow_pos ℓ.base_pos ℓ.n
  exact ⟨z,hl,(hn.trans hz.space).mono (by omega),o,hs,hz⟩

end Stack
end Atlas
end Mott
