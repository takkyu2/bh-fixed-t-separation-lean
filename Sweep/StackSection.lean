module

public import Sweep.FarHit
public import Sweep.StripTransfer
public import Mott.Fast
public import Mott.Slice

/-! # An embedded physical section and the cost of every absorbing pin -/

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


variable {q l r : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}

def capPins (ℓ : Layout H) (M m : ℕ) := m * (2*((M+1)*H^3*(ℓ.b^ℓ.n)^3))

theorem book_pins [Fintype ι]
    (hc : Costs ℓ M C S ε) (hl : 2*(C+S) ≤ M)
    (he : ∀ j, Twin (B₀.atlas j) (B₁.atlas j) e)
    (hf : ∀ j, (B₀.atlas j).OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε)
    (hr : ∀ j, (B₁.atlas j).OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε) :
    ∃ P, Duplex B₀ B₁ e ℓ A₀ C S ε P ∧ P.card ≤ capPins ℓ M m := by
  let U j := (B₀.atlas j).largePins ℓ (A₀ j) ∪ ((B₁.atlas j).largePins ℓ (A₀ j)).image e.symm
  let P := univ.biUnion U
  have hp (j) : U j ⊆ P := subset_biUnion_of_mem U (mem_univ j)
  have hu (j) : OnCuts (U j) := union_cuts cutoff ((he j).symm.cuts cutoff)
  refine ⟨P,⟨hc,hl,?_,he,hf,hr,?_⟩,?_⟩
  · intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact hu j _ hj
  · intro j
    refine ⟨subset_union_left.trans (hp j),fun z hz => ?_⟩
    exact mem_image.mpr ⟨_,hp j (mem_union_right _ (mem_image_of_mem (e.symm) hz)),by simp⟩
  have hb (j) : (U j).card ≤ 2*((M+1)*H^3*(ℓ.b^ℓ.n)^3) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ((B₀.atlas j).large_size _ _)
      (card_image_le.trans ((B₁.atlas j).large_size _ _)))
  exact card_biUnion_le.trans ((sum_le_sum (fun j _ => hb j)).trans_eq (by simp [capPins]))

def week (m N M : ℕ) := m*((M+1)*(N+1))

structure Realized [Fintype ι] [NeZero L] (B₀ B₁ : Stack ι (Fin m) p N M H)
    (e : Perm (Port p N M)) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (u : Occ (Site L) q) (σ : Toss ι → Wiring q) (C S : ℕ) (ε : ℝ)
    (P : Finset (Port p N M)) (Z₀ : Fin q ↪ Port p N M) : Prop where
  both : Duplex B₀ B₁ e ℓ A₀ C S ε P
  different : B₀.Different ℓ A₀
  line : B₀.Passage ℓ A₀
  size : P.card ≤ capPins ℓ M m
  zone : ℓ.zoned L
  cut : ∀ i, (Z₀ i).1.2 = 0
  home : ∀ i, B₀.homeAt (Z₀ i) = coords (place u i)
  period : ∀ c i, (B₀.machine.run c ^ week m N M) (Z₀ i) = Z₀ (σ c i)
  start_pos : ∀ i, (Z₀ i).1 = (0,0) ∧ (B₀.tag (Z₀ i).2).val = 0
  section_exact : ∀ c, SectionOf (B₀.machine.run c) (σ c) Z₀
  tags : ∀ z v, B₀.machine.Leads z v →
    B₀.tag v.2 = if z.1 = terminal N M then finRotate _ (B₀.tag z.2) else B₀.tag z.2

variable [Fintype ι] [NeZero L] [NeZero m]

namespace Realized
variable (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
include h

theorem quick
    (hb : Bands ℓ k r) (hi : m ≤ ℓ.b^k) (hn : 8*(r+1) ≤ n)
    (hr : 0 < r) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ r*δ^2)
    (t : ℕ) (i j : Fin q)
    (hx : ℓ.clear4 k n (Cylinder.pad A₀) (B₀.homeAt (Z₀ i)))
    (hy : ¬Near (radius ℓ k n) (B₀.homeAt (Z₀ i)) (B₀.homeAt (Z₀ j))) :
    (fair ι).law.event (fun c => Short (σ c) t i j) ≤
      δ + ℓ.noise k n (ε^3) +
      (fair ι).law.event (fun c => Z₀ i ∈ shadow (B₀.machine.run c) (t*week m N M) P) := by
  have hh := h.both.brief h.line h.different hb hi hn (h.cut i) (h.cut j) hx hy hr hδ hq
    (t*week m N M)
  refine (Weighted.event_mono _ ?_).trans (((fair ι).law.event_or _ _).trans
    (add_le_add_left hh _))
  intro c _ he
  exact or_iff_not_imp_right.mpr fun hn => ⟨he.map (h.period c),hn⟩

theorem shadow_bound (t : ℕ) (c : Toss ι) :
    (shadow (B₀.machine.run c ^ (N+1)) (t*m*(M+1)) P).card ≤ 2*m^2*rush ℓ N M t := by
  refine (shadow_size _ _ _).trans ((Nat.mul_le_mul_left _ h.size).trans ?_)
  have hm : 0 < m := NeZero.pos m
  rw [capPins,rush]
  have ht : t*m*(M+1)+1 ≤ (t*(M+1)+1)*m := by
    rw [add_mul,one_mul,show t*m*(M+1) = t*(M+1)*m by ring]; omega
  exact (Nat.mul_le_mul_right _ ht).trans_eq (by ring)

end Realized
end Stack
end Atlas
end Mott
