module

public import Sweep.OrbitRead

/-! # Moving a current observation by a full row or over the time seam -/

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

def OrderedTags (B₀ : Stack ι (Fin m) p N M H) :=
  ∀ z v, B₀.machine.Leads z v →
    B₀.tag v.2 = if z.1 = terminal N M then finRotate _ (B₀.tag z.2) else B₀.tag z.2

def tagBefore (j : Fin m) (i : Fin (M+1)) :=
  if i = Fin.last M then (finRotate m).symm j else j

variable (ht : T ⊆ P) (hp : OnCuts P) (hf : B₀.Passage ℓ A₀)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M)
  (hs : sheltered ℓ A₀ I δ o)

variable (hsq : B₀.OrderedTags)

include ht hp hw hf hm hs hsq

theorem preceding (hz : Within m R o (B₀.node z)) (hr : R+2 ≤ 12)
    (hc : z.1 = cut N (finRotate _ i)) :
    ∃ y, Within m (R+2) o (B₀.node ((B₀.atlas (tagBefore (B₀.tag z.2) i)).mark i y)) ∧
      I.outflow z ≤ I.outflow ((B₀.atlas (tagBefore (B₀.tag z.2) i)).mark i y) := by
  have hn : z ∉ P := fun hh => hs.2.away z hh (hz.space.mono (by omega))
  let u := I.path z 1
  have hl : B₀.machine.Leads u z := (I.edge z 0).1
  have hu : Within m (R+1) o (B₀.node u) :=
    hz.trans (hf.arrival tree_base hl hs.1 hz (by omega)).symm
  have hh : I.outflow z ≤ I.outflow u := (I.relay hn).symm.le.trans (I.edge z 0).2.1
  obtain ⟨y,hy,hg,he⟩ := previous_cut I ht hp hf hw hm hs hu (by omega)
  have ht' : u.1 = (i,Fin.last N) := by
    obtain ⟨w,hw'⟩ := hl
    apply (tick N M).injective
    rw [← B₀.clock.phase w u,hw',hc,tick_edge]; rfl
  have hj : tagBefore (B₀.tag z.2) i = B₀.tag u.2 := by
    rw [hsq _ _ hl,ht']
    let : NeZero m := ⟨(Fin.pos (B₀.tag z.2)).ne'⟩
    by_cases h : i = Fin.last M <;> simp [tagBefore,terminal,h]
  refine ⟨y,?_,?_⟩
  · rw [hj,column_back hm hg]
    exact hu.trans (spatial _ hy)
  rw [hj]
  rw [ht'] at he
  exact hh.trans he

end Stack
end Atlas
end Mott
