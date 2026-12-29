module

public import Sweep.SyncFilm
public import Sweep.OrbitTree

/-! # Restriction to a smaller box preserves both simultaneous success conditions -/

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


variable {l : ℕ}

theorem crop_nodes (hl : l ≤ ℓ.d) (he : ℓ.n ≤ l) (i : ℓ.Index l)
    (hx : X ∈ tiles (ℓ.b^(l-ℓ.n)) (ℓ.root l i)) :
    X ∈ tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o := by
  have hu := tiles_subset (pow_pos ℓ.base_pos (l-ℓ.n)) (pow_pos ℓ.base_pos _) (ℓ.root_mem l i)
  rw [← pow_add,show l-ℓ.n+(ℓ.d-l) = ℓ.d-ℓ.n by omega] at hu
  exact hu hx

theorem planted.crop (h : B₀.planted ℓ A₀ P c) (hl : l ≤ ℓ.d) (he : ℓ.n ≤ l) (i : ℓ.Index l) :
    B₀.planted (ℓ.crop he i) (fun j => ℓ.useful (A₀ j)) P c := by
  obtain ⟨hp,ho,hH,hm,ht,hc,hf⟩ := h
  refine ⟨⟨hp.clock,fun z hz => hp.listed z (accepted hz),?_⟩,ho,hH,hm,ht,?_,?_⟩
  · intro z v hz D hD
    refine hp.barrier z v hz D ⟨fun X hx => Layout.crop_subset hl he i (hD.1 X hx),?_⟩
    intro X Y hx hy hn
    exact ⟨accepted (hD.2 X Y hx hy hn).1,accepted (hD.2 X Y hx hy hn).2⟩
  · intro X hx
    exact Layout.prune (hc.chain ℓ.base_pos ht le_rfl ℓ.height (crop_nodes hl he i hx)) ℓ.height
  intro X hx
  exact intact_inherit (fun _ _ h j hj hA => h j hj (accepted hA)) (hf _ (crop_nodes hl he i hx))

end Stack
end Atlas
end Mott
