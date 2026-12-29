module

public import Sweep.Pulse

/-! # Retaining a high point on an interior row near a safe crossing -/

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


def hot (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (I : Current (pulse z₀) B₀.machine P c) (h : ℝ) (w : Node) :=
  ∃ j : Fin m, j.val = w.1 ∧
    1 ≤ (openRows (F := B₀.atlas j) ℓ I (B₀.localTree ℓ A₀ P c j) w.2 h).card

variable (hf : B₀.Passage ℓ A₀)
  (hg : ∀ j, (B₀.atlas j).OpenGround ℓ (pulse z₀) P c (B₀.localTree ℓ A₀ P c j))
  (hs : SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) o)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M)

include hf hs

omit [Fintype ι] in
theorem ground_tile (hz : Within m R o (B₀.node z)) (hr : R ≤ 15) :
    B₀.localTree ℓ A₀ P c (B₀.tag z.2) 0 (B₀.region z) ∧
      z.2 = (B₀.atlas (B₀.tag z.2)).name (B₀.homeAt z) := by
  have ha : B₀.fullTree ℓ A₀ P c 0 (B₀.node z) := by simpa only [up_one] using hs _ (hz.mono hr)
  exact ⟨tree_cover ha,hf.listed _ (tree_base _ _ ha)⟩

include hw hg hm

theorem rewind_light (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15) :
    ∃ y, Near 1 (B₀.region z) (parent H y) ∧
      Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c (B₀.tag z.2) 0) y ∧
      I.outflow z ≤ I.outflow ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y) := by
  let j := B₀.tag z.2
  have ht := ground_tile hf hs hz (by omega)
  have hd := (strip_forest_fit ht.1)
  let i : Fin (M+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun hh => by have := congrArg Fin.val hh; simp [i] at this
  have hh := ℓ.speed
  obtain ⟨y,hy,ht'⟩ := open_before (F := B₀.atlas j) I (hg j).cuts (hg j).inspect.cuts (hd i hi).sound
    (by omega) ((mem_tiles ℓ.width).mpr rfl) ht.2
  refine ⟨y,close_box ℓ.width hy (by omega),?_,ht'⟩
  intro x hx
  have hu := close_box ℓ.width (hy.trans hx) (by omega)
  have hv := hs _ ((hz.trans (spatial j hu)).mono hr)
  rw [up_one] at hv
  exact tree_cover hv

end Stack
end Atlas
end Mott
