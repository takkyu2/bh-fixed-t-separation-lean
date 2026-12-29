module

public import Sweep.Watch

/-! # Lifting a high-current route to the four-dimensional cylinder -/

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


theorem Walk_boundary (hg : Grounded ℓ A₀ G₀)
    (hn : ∀ u, Walk m (B₀.openAt G₀ f h) o u → u.2 ∈ ℓ.blocks) (j : Fin m) :
    observed ℓ (A₀ j) (fun x => Walk m (B₀.openAt G₀ f h) o (j.val,x)) := by
  refine ⟨fun x hx => hn _ hx,?_⟩
  intro x y hx hy he
  have hs : SafeAt m 1 15 (G₀ 0) (j.val,x) := by
    by_contra hu
    exact hy (hx.step (fun hf => (hu hf).elim) (spatial j he))
  exact ⟨safe_cell hs hg (Within.refl 0 j.isLt) (by decide),
    safe_cell hs hg (spatial j he) (by decide)⟩

theorem Passage.hop (hf : B₀.Passage ℓ A₀) (hg : Grounded ℓ A₀ G₀)
    (hn : ∀ u, Walk m (B₀.openAt G₀ f h) o u → u.2 ∈ ℓ.blocks) (hh : h ≤ f z)
    (hl : B₀.machine.Leads z v) (hz : Walk m (B₀.openAt G₀ f h) o (B₀.node z)) :
    Walk m (B₀.openAt G₀ f h) o (B₀.node v) := by
  let j := B₀.tag z.2
  have hq : Walk m (B₀.openAt G₀ f h) o (j.val,B₀.region v) := by
    by_contra hw
    have he := hf.barrier z v hl _ (Walk_boundary hg hn j) (fun he => hw (he.mp hz))
    exact hw (hz.step (fun _ => ⟨_,Within.refl _ j.isLt,hh⟩) (spatial j he))
  have ht := hf.clock z v hl
  have hk : Within m 1 (j.val,B₀.region v) (B₀.node v) :=
    ⟨j.isLt,(B₀.tag v.2).isLt,Near.refl _ _,ht.time⟩
  refine hq.step (fun hs => ⟨z,?_,hh⟩) hk
  have he := hf.arrival hg hl hs hk (by decide)
  exact spatial j he.space.symm

theorem Passage.escape (hf : B₀.Passage ℓ A₀) (hg : Grounded ℓ A₀ G₀)
    (hb : ∀ u, Near R (B₀.region z₀) u → u ∈ ℓ.blocks)
    (hy : ¬Near R (B₀.region z₀) (B₀.region v))
    (hv : B₀.machine.High P f h v z₀) :
    ∃ w, Walk m (B₀.openAt G₀ f h) (B₀.node z₀) w ∧ ¬Near R (B₀.region z₀) w.2 := by
  by_contra! hn
  have he (u) (hu : Walk m (B₀.openAt G₀ f h) (B₀.node z₀) u) : u.2 ∈ ℓ.blocks :=
    hb _ (hn u hu)
  have hw (z) (ht : B₀.machine.High P f h v z)
      (hz : Walk m (B₀.openAt G₀ f h) (B₀.node z₀) (B₀.node z)) :
      Walk m (B₀.openAt G₀ f h) (B₀.node z₀) (B₀.node v) := by
    induction ht with
    | last hd hl => exact hf.hop hg he hd hl hz
    | step hd hl _ _ ih => exact ih (hf.hop hg he hd hl hz)
  exact hy (hn _ (hw _ hv (.start (B₀.tag z₀.2).isLt)))

theorem blocks_of_chain (hk : k ≤ ℓ.d)
    (hc : Cylinder.chain ℓ.b ℓ.d ℓ.o D k (up (ℓ.b^k) w)) :
    w.2 ∈ ℓ.blocks := by
  have he : parent (ℓ.b^k) w.2 ∈ tiles (ℓ.b^(ℓ.d-k)) ℓ.o := hc.1
  have hb := ℓ.base_pos
  rwa [mem_tiles (by positivity),← parent_mul,← pow_add, Nat.add_sub_of_le hk,
    ← mem_tiles (by positivity)] at he

end Stack
end Atlas
end Mott
