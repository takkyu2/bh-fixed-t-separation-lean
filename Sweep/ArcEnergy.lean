module

public import Sweep.ArcWarm

/-! # Radial energy for the excursion that completes the exposed arc -/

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


variable [Fintype ι] {Q : Finset (Port p N M)} (I : Current Y B₀.machine Q c)

variable {r : ℕ} (d0 : Detached B₀ P z₀ I)
include d0

theorem bright_sum
    (hg : ∀ j, (B₀.atlas j).OpenGround ℓ (pulse z₀) P c (B₀.localTree ℓ A₀ P c j))
    (hb : Bands ℓ k r) (hp : 0 < h)
    {a : Fin r → Node} (ha : ∀ i, bright ℓ A₀ P I h (a i))
    (hs : ∀ i j, i ≠ j → ¬ Near (ℓ.b^k) (a i).2 (a j).2) :
    r * h^2 ≤ ℓ.cost * 2 := by
  choose tag _ ht using ha
  let g : Fin r → Point := fun i => (a i).2
  have hl : ℓ.light 1 univ g := by
    have h₁ : ∀ i j, i ≠ j → ¬Near (1*ℓ.b^k) (g i) (g j) := by simpa [g]
    have h₂ := spaced_sparse (d := ℓ.d) (by decide : 0 < 1) ℓ.base_pos ℓ.growth hb.rate h₁
    rwa [show parent 1 ∘ g = g from funext fun i => parent_one _] at h₂
  let U (j : Fin m) := univ.filter fun i => tag i = j
  have hu (j : Fin m) : (U j).card ≤ ℓ.capacity :=
    (card_filter_le _ _).trans (by simpa using hb.size)
  have hj (j : Fin m) : (∑ i ∈ U j, h^2) ≤ ℓ.cost * ∑ i, partDebit I B₀.tag j i := by
    have hc : ((U j).card:ℝ) ≤ 1 * ℓ.capacity := by simpa using hu j
    have hd := (hg j).sealed_high (w := fun _ => h) (f := g)
      (tag := B₀.tag) (j := j) (S := 1) I (d0.shift j) (B₀.assign j)
      zero_le_one (Sparse.mono hl (filter_subset _ _ : U j ⊆ univ)) hc (fun _ _ => hp.le)
    simp only [Nat.cast_one,one_mul,mul_one] at hd
    apply hd
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact ht i
  have he := sum_le_sum (s := univ) fun j _ => hj j
  have hv : ∑ j, ∑ _i ∈ U j, h^2 = ∑ _i : Fin r, h^2 :=
    sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin m)))
      (fun i _ => mem_univ (tag i)) (fun _ => h^2)
  rw [hv,← mul_sum] at he
  have hd := part_sum (F := B₀.atlas (B₀.tag z₀.2)) I B₀.tag
  simpa [d0.start] using he.trans (mul_le_mul_of_nonneg_left hd ℓ.nonneg)

theorem arc_flow (hg : B₀.Guard ℓ A₀ C S ε P) (hf : B₀.Passage ℓ A₀)
    (hb : Bands ℓ k r) (hi : m ≤ ℓ.b^k) (hn : 8*(r+1) ≤ n)
    (hz : z₀.1.2 = 0) (he : ∀ j, z₀ ∉ (B₀.atlas j).largePins ℓ (A₀ j))
    (ha : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt z₀))
    (hy : ¬Near (radius ℓ k n) (B₀.homeAt z₀) (B₀.homeAt v))
    (ht : ¬B₀.Bad ℓ A₀ P k n z₀ c)
    (hp : 0 < h) (hv : B₀.machine.High Q I.outflow h v z₀) :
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
    (fun _ ho hq => nearby_bright I d0 hf hq hb.pad hm hp ho) hk hw hw'
    (fun w hw hh => ⟨ha.covered hn w hw hi hh,h₂.covered hn w hw hi hh⟩)
  exact bright_sum I d0 hu hb hp (fun i => (ha' i).1.resolve_right (ha' i).2) hs

end Stack
end Atlas
end Mott

