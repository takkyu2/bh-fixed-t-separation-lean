module

public import Sweep.OrbitWalk

/-! # A passage from a remote observation back towards its possible sources -/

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

theorem Passage.reverse_hop (hf : B₀.Passage ℓ A₀) (hg : Grounded ℓ A₀ G₀)
    (hn : ∀ u, Walk m (B₀.openAt G₀ f h) o u → u.2 ∈ ℓ.blocks) (hh : h ≤ f z)
    (hl : B₀.machine.Leads z v) (hv : Walk m (B₀.openAt G₀ f h) o (B₀.node v)) :
    Walk m (B₀.openAt G₀ f h) o (B₀.node z) := by
  let j := B₀.tag z.2
  have ht := hf.clock z v hl
  have hk : Within m 1 (B₀.node v) (j.val,B₀.region v) :=
    ⟨(B₀.tag v.2).isLt,j.isLt,Near.refl _ _,ht.symm.time⟩
  have hq := hv.step (fun hs => ⟨z,(hf.arrival hg hl hs
    (Within.refl 0 (B₀.tag v.2).isLt) (by decide)).symm,hh⟩) hk
  by_contra hw
  have he := hf.barrier z v hl _ (Walk_boundary hg hn j) (fun he => hw (he.mpr hq))
  have hu : Within m 1 (j.val,B₀.region v) (B₀.node z) := spatial j he.symm
  exact hw (hq.step (fun _ => ⟨z,hu,hh⟩) hu)

theorem Passage.backwards (hf : B₀.Passage ℓ A₀) (hg : Grounded ℓ A₀ G₀)
    (hb : ∀ u, Near R (B₀.region v) u → u ∈ ℓ.blocks)
    (hy : ¬Near R (B₀.region v) (B₀.region z₀))
    (hv : B₀.machine.High P f h v z₀) :
    ∃ w, Walk m (B₀.openAt G₀ f h) (B₀.node v) w ∧ ¬Near R (B₀.region v) w.2 := by
  by_contra! hn
  have he (u) (hu : Walk m (B₀.openAt G₀ f h) (B₀.node v) u) : u.2 ∈ ℓ.blocks :=
    hb _ (hn u hu)
  have hw (z) (ht : B₀.machine.High P f h v z) :
      Walk m (B₀.openAt G₀ f h) (B₀.node v) (B₀.node z) := by
    induction ht with
    | last hd hl => exact hf.reverse_hop hg he hd hl (.start (B₀.tag v.2).isLt)
    | step hd hl _ _ ih => exact hf.reverse_hop hg he hd hl ih
  exact hy (hn _ (hw _ hv))

variable [Fintype ι] (I : Current (plain T) B₀.machine P c) {r : ℕ} {T' : Finset (Port p N M)}

def Reachable (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι)
    (k r : ℕ) (v : Port p N M) :=
  B₀.Window ℓ A₀ P c k r (B₀.region v) ∧
    ∀ z ∈ P, ¬Near (reach (ℓ.b^(k+1)) r) (B₀.region v) (B₀.region z)

theorem from_far (ht : T ⊆ P) (hp : OnCuts P) (hk : k+1 ≤ ℓ.d)
    (hf : B₀.Passage ℓ A₀) (hg : Spacious ℓ m M k r P.card δ)
    (hv : B₀.Reachable ℓ A₀ P c k r v)
    (J : Current (plain T') B₀.machine P c) (ht' : T' ⊆ P) (hh : 0 < J.outflow v) :
    ∃ o, sheltered ℓ A₀ I δ o ∧
      ∃ z, Within m 1 o (B₀.node z) ∧ J.outflow v ≤ J.outflow z := by
  have hb (u) (hu : Near (reach (ℓ.b^(k+1)) r) (B₀.region v) u) : u ∈ ℓ.blocks :=
    blocks_of_chain hk (hv.1 ((B₀.tag v.2).val,u) (B₀.tag v.2).isLt hu).1
  have hm : v ∉ P := fun hv' => hv.2 _ hv' (Near.refl _ _)
  rw [← J.relay hm] at hh ⊢
  obtain ⟨z,hz,hw⟩ := J.high_path hh
  obtain ⟨w,hw,hy⟩ := hf.backwards (tree_base (P := P) (c := c)) hb (hv.2 z (ht' hz)) hw
  obtain ⟨o,ho,he⟩ := shelteredWalk I ht hp hk hg hv.1 hw hy
  exact ⟨o,he,ho he.1⟩

end Stack
end Atlas
end Mott
