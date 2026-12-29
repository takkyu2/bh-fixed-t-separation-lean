module

public import Sweep.OrbitClear

/-! # Finding simultaneous regular points along spatial or electrical paths -/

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


variable [Fintype ι] (I : Current (plain T) B₀.machine P c)
  {r : ℕ} {a₀ : Fin r → Node}

def Window (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (k r : ℕ) (x : Point) :=
  ∀ w : Node, w.1 < m → Near (reach (ℓ.b^(k+1)) r) x w.2 →
    B₀.fullTree ℓ A₀ P c (k+1) (up (ℓ.b^(k+1)) w)

def sheltered (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (I : Current (plain T) B₀.machine P c) (δ : ℝ) (o : Node) :=
  SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) o ∧ Steady ℓ A₀ I δ o

theorem shelteredWalk (ht : T ⊆ P) (hp : OnCuts P) (hk : k+1 ≤ ℓ.d)
    (hg : Spacious ℓ m M k r P.card δ)
    (hx : B₀.Window ℓ A₀ P c k r o.2)
    (hw : Walk m D o w) (hy : ¬Near (reach (ℓ.b^(k+1)) r) o.2 w.2) :
    ∃ u, D u ∧ sheltered ℓ A₀ I δ u := by
  have hl : Layers ℓ.b ℓ.d (B₀.fullTree ℓ A₀ P c) := layers_joined ℓ.base_pos _ _ _ _
  obtain ⟨a,ha,hs⟩ := hl.marks (wide ℓ)
    (Q := fun u => D u ∧ SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) u)
    (fun u hu hv => ⟨u,Near.refl _ _,hu,hv⟩) hk hw hy hx
  obtain ⟨u,hu⟩ := steady_some I ht hp hg hs
  exact ⟨a u,(ha u).1.1,(ha u).1.2,hu⟩

omit [Fintype ι] in
theorem axis_ray (j : Fin m) (x : Point) (a : ℕ) :
    Walk m (fun u => u.1 = j.val) (j.val,x) (j.val,fun i => x i + a) := by
  induction a with
  | zero => exact .start j.isLt
  | succ a ih =>
    exact ih.step rfl (spatial j (fun i => by omega))

theorem at_row (ht : T ⊆ P) (hp : OnCuts P) (hk : k+1 ≤ ℓ.d)
    (hg : Spacious ℓ m M k r P.card δ)
    (hx : B₀.Window ℓ A₀ P c k r x) (j : Fin m) :
    ∃ o, o.1 = j.val ∧ sheltered ℓ A₀ I δ o := by
  let R := reach (ℓ.b^(k+1)) r
  refine shelteredWalk I ht hp hk hg (o := (j.val,x)) hx (axis_ray j x (R+1)) ?_
  intro hu
  have h : x 0 + (R+1) ≤ x 0 + R := (hu 0).2
  omega

end Stack
end Atlas
end Mott
