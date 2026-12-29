module

public import Sweep.ReadProof

/-! # A single real function of the finite local record for all ambient boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [Fintype τ] [DecidableEq τ] {m₀ j : ℕ} {r : ℝ} {b : LocalTerm} {i : Axis}
  {a : Disk R} {z : Survey R K n m} {v w : ℝ}


def Observes (τ : Type) [Fintype τ] [DecidableEq τ] (d m₀ k j : ℕ)
    (r : ℝ) (b : LocalTerm) (i : Axis) (a : Disk R) (z : Survey R K n m) (v : ℝ) :=
  ∃ L p : ℕ, ∃ (_ : NeZero L) (_ : NeZero p), ∃ (B : Book τ L K n m p d)
    (h : width R ≤ L) (u : Site L) (ξ : Noise L K n m), B.recordAt h u ξ = z ∧
      B.rollField m₀ k j r b i (pointAt h 0 a) ξ u = v

theorem Observes.unique (hr : k+m₀+1+j+5 ≤ R)
    (hv : Observes τ d m₀ k j r b i a z v) (hw : Observes τ d m₀ k j r b i a z w) : v = w := by
  obtain ⟨L,p,hL,hp,B,hl,u,ξ,e,rfl⟩ := hv
  obtain ⟨M,q,hM,hq,C,hm,u',η,f,rfl⟩ := hw
  exact record_field (e.trans f.symm) hr a r b i

def readField (τ : Type) [Fintype τ] [DecidableEq τ] (d m₀ k j : ℕ)
    (r : ℝ) (b : LocalTerm) (i : Axis) (a : Disk R) (z : Survey R K n m) :=
  if h : ∃ v, Observes τ d m₀ k j r b i a z v then h.choose else 0

variable [NeZero L] [NeZero p]

theorem read_correct (hr : k+m₀+1+j+5 ≤ R) (B : Book τ L K n m p d)
    (hl : width R ≤ L) (r : ℝ) (b : LocalTerm) (i : Axis) (a : Disk R)
    (ξ : Noise L K n m) (u : Site L) :
    readField τ d m₀ k j r b i a (B.recordAt hl u ξ) =
      B.rollField m₀ k j r b i (pointAt hl 0 a) ξ u := by
  have he : Observes τ d m₀ k j r b i a (B.recordAt hl u ξ)
      (B.rollField m₀ k j r b i (pointAt hl 0 a) ξ u) :=
    ⟨L,p,inferInstance,inferInstance,B,hl,u,ξ,rfl,rfl⟩
  unfold readField
  split
  · rename_i h
    exact Observes.unique hr h.choose_spec he
  exact False.elim (by rename_i h; exact h ⟨_,he⟩)

end Mott.Spatial
