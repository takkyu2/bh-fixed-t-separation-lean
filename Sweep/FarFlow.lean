module

public import Sweep.HotSum

/-! # A remote terminal forces many spatially separated crossings -/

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


variable [Fintype ι] (I : Current (pulse z₀) B₀.machine P c)


variable {r : ℕ}

omit [Fintype ι] in
theorem wide (ℓ : Layout H) : 32768 ≤ ℓ.b := by
  have hs := ℓ.growth
  have hb := ℓ.scale.margin
  have hw : (32768:ℝ) ≤ ℓ.b := by nlinarith
  exact_mod_cast hw

def Bad (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (k n : ℕ) (z : Port p N M) :=
  fun c => ¬canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (B₀.FailureTest ℓ A₀ P c)) ∨
    ¬ℓ.clear4 k n (Cylinder.pad (B₀.FailureTest ℓ A₀ P c)) (B₀.homeAt z)

theorem remote_flow (hg : B₀.Guard ℓ A₀ C S ε P) (hf : B₀.Passage ℓ A₀)
    (hb : Bands ℓ k r) (hi : m ≤ ℓ.b^k) (hn : 8*(r+1) ≤ n)
    (hz : z₀.1.2 = 0) (he : ∀ j, z₀ ∉ (B₀.atlas j).largePins ℓ (A₀ j))
    (ha : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt z₀))
    (hy : ¬Near (radius ℓ k n) (B₀.homeAt z₀) (B₀.homeAt v))
    (ht : ¬B₀.Bad ℓ A₀ P k n z₀ c)
    (hp : 0 < h) (hv : B₀.machine.High P I.outflow h v z₀) :
    r * h^2 ≤ ℓ.cost * 2 := by
  have hk := hb.height.trans ℓ.height
  have h₁ : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (B₀.FailureTest ℓ A₀ P c)) :=
    by_contra fun h => ht (.inl h)
  have h₂ : ℓ.clear4 k n (Cylinder.pad (B₀.FailureTest ℓ A₀ P c)) (B₀.homeAt z₀) :=
    by_contra fun h => ht (.inr h)
  have hu := hg.open hi hb.height hz ha he h₁
  let j₀ := B₀.tag z₀.2
  have hx (u) (hu : Near (reach (ℓ.b^k) r) (B₀.region z₀) u) : u ∈ ℓ.blocks :=
    blocks_of_chain hk (ha.covered hn (j₀.val,u) j₀.isLt hi hu)
  have hy' : ¬ Near (reach (ℓ.b^k) r) (B₀.region z₀) (B₀.region v) :=
    fun h => hy ((distance_to_tile ℓ.width h).mono (cover_radius ℓ.base_pos hn))
  obtain ⟨w,hw,hw'⟩ := hf.escape (tree_base (P := P) (c := c)) hx hy' hv
  have hl : Layers ℓ.b ℓ.d (B₀.fullTree ℓ A₀ P c) := layers_joined ℓ.base_pos _ _ _ _
  have hm : 0 < M := by have := hg.costs.duration; have := hg.long; omega
  obtain ⟨a,ha',hs⟩ := hl.marks (wide ℓ)
    (fun _ ho hq => nearby_hot I hf hu hq hb.pad hm hp ho) hk hw hw'
    (fun w hw hh => ⟨ha.covered hn w hw hi hh,h₂.covered hn w hw hi hh⟩)
  exact hot_sum I hz hu hb hp (fun i => (ha' i).1.resolve_right (ha' i).2) hs

end Stack
end Atlas
end Mott
