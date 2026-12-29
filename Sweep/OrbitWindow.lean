module

public import Sweep.OrbitTest
public import Sweep.MiddleLabel
public import Sweep.PlantRealized

/-! # From a single clear neighbourhood to all the scales used by the probes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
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


variable {q l r j₀ a₀ : ℕ}
  {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L] [NeZero m]
  {Q : Finset (Port p N M)} {w₀ : Fin q → ℝ} {t η fee cap : ℝ}

structure Scope (ℓ : Layout H) (m j₀ k n r l : ℕ) (δ : ℝ) : Prop where
  small : Bands ℓ j₀ l
  bands : m ≤ ℓ.b^j₀
  time : 8*(l+1) ≤ n
  positive : 0 < l
  delta : 0 < δ
  enough : ℓ.cost*2 ≤ l*δ^2
  next : j₀ ≤ k+1
  depth : k+1 ≤ ℓ.d
  many : 0 < r
  span : (reach (ℓ.b^(k+1)) r + 1) * H ≤ radius ℓ j₀ n
  weight : 4^k*(r:ℝ) ≤ (ℓ.σ^k)^2

theorem chain_rise {d k t : ℕ} (hb : 0 < b) (hc : Cylinder.chain b d x D k (up (b^k) o))
    (hk : k ≤ t) (ht : t ≤ d) : Cylinder.chain b d x D t (up (b^t) o) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,up_mul]
  refine ⟨?_,fun j hj => ?_⟩
  · rw [show d-(k+v) = d-k-v by omega]
    exact tiles_up hb (by omega : v ≤ d-k) hc.1
  have h := hc.2 (v+j) (by omega)
  rwa [← Nat.add_assoc,pow_add,up_mul] at h

variable (W : Scope ℓ m j₀ k n r l δ)
include W

omit [NeZero m] in
theorem Scope.fill (ha : ℓ.clear4 j₀ n D x) (z : Node) (hz : z.1 < m)
    (he : Near (reach (ℓ.b^(k+1)) r) (parent H x) z.2) :
    Cylinder.chain ℓ.b ℓ.d ℓ.o D (k+1) (up (ℓ.b^(k+1)) z) := by
  let y := corner H z.2
  have hy : parent H y = z.2 := parent_corner ℓ.width _
  have h := ha y ((distance_to_tile (R := reach (ℓ.b^(k+1)) r) (x := x) (y := y) ℓ.width (by rwa [hy])).mono W.span)
  rw [Layout.sideAt,parent_mul,hy] at h
  refine chain_rise ℓ.base_pos ?_ W.next W.depth
  rw [up,Nat.div_eq_of_lt (hz.trans_le W.bands)]
  exact h

omit [Fintype ι] [NeZero m] in
theorem Scope.reach (ha : ℓ.clear4 j₀ n (Cylinder.pad A₀) (B₀.homeAt z))
    (hh : ¬B₀.Bad ℓ A₀ Q j₀ n z c)
    (hf : ∀ v ∈ Q, ¬Near (radius ℓ j₀ n) (B₀.homeAt z) (B₀.homeAt v)) :
    B₀.Reachable ℓ A₀ Q c k r z := by
  have hu : ℓ.clear4 j₀ n (Cylinder.pad (B₀.FailureTest ℓ A₀ Q c)) (B₀.homeAt z) :=
    by_contra fun h => hh (.inr h)
  exact ⟨fun w hw hl => ⟨W.fill ha w hw hl,W.fill hu w hw hl⟩,
    fun v hv he => hf v hv ((distance_to_tile ℓ.width he).mono W.span)⟩

end Stack
end Atlas
end Mott
