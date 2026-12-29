module

public import Sweep.OrbitBack

/-! # Reading the local mean from a live slot at a sheltered point -/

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
variable (ht : T ⊆ P) (hp : OnCuts P) (hf : B₀.Passage ℓ A₀)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M)
  (hs : sheltered ℓ A₀ I δ o)

include ht hp hw hs in
theorem representative (hj : o.1 = j.val) (hi : i ≠ 0) :
    ∃ y, Near 1 o.2 (parent H y) ∧ B₀.sees ℓ A₀ P c j i o y := by
  let u := corner H o.2
  have he : parent H u = o.2 := parent_corner ℓ.width _
  have hg : Safe H H (B₀.localTree ℓ A₀ P c j 0) u := by
    intro t hn
    have hv : Within m 1 o (j.val, parent H t) := by
      have h := close_box ℓ.width hn le_rfl
      rw [he] at h
      have ho : o = (j.val,o.2) := Prod.ext hj rfl
      exact ho.symm ▸ spatial j h
    apply tree_cover
    simpa only [up_one] using hs.1 _ (hv.mono (by decide))
  have hd := free_terrain (A := A₀ j) (F := B₀.atlas j) (ℓ := ℓ) I ht hp hi
  obtain ⟨y,hy,hz⟩ := hd.find u (fun t ht => hg t (ht.mono (by omega)))
  have hn : Near 1 o.2 (parent H y) := he ▸ close_box ℓ.width hy (by omega)
  have hu := Safe.shift (A := B₀.localTree ℓ A₀ P c j 0) hg hy
    (show ℓ.B/16+32*ℓ.B ≤ H by omega)
  exact ⟨y,hn,hi,hn.mono (by decide),(spine_zero.mp hu.center).spine ℓ.base_pos,hu,hz.1,unlocked⟩

include ht hp hw hf hm hs

theorem previous_cut (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15) :
    ∃ y, Near 1 (B₀.region z) (parent H y) ∧
      Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c (B₀.tag z.2) 0) y ∧
      I.outflow z ≤ I.outflow ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y) := by
  let j := B₀.tag z.2
  have ht₀ := ground_tile hf hs.1 hz (by omega)
  have hd := (strip_forest_fit ht₀.1)
  let i : Fin (M+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun hh => by have := congrArg Fin.val hh; simp [i] at this
  have hh := ℓ.speed
  obtain ⟨y,hy,ht'⟩ := open_before (F := B₀.atlas j) I hp (hp.mono ht) (hd i hi).sound
    (by omega) ((mem_tiles ℓ.width).mpr rfl) ht₀.2
  refine ⟨y,close_box ℓ.width hy (by omega),?_,ht'⟩
  intro x hx
  have hu := close_box ℓ.width (hy.trans hx) (by omega)
  have hv := hs.1 _ ((hz.trans (spatial j hu)).mono hr)
  rw [up_one] at hv
  exact tree_cover hv


theorem read_near (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 12)
    (hi : z.1.1 ≠ 0) (h₁ : 0 < I.outflow z) :
    I.outflow z ≤ tone ℓ A₀ I (B₀.tag z.2) z.1.1 + δ := by
  obtain ⟨y,hy,hu,he⟩ := previous_cut I ht hp hf hw hm hs hz (by omega)
  have hh := hs.2.close (B₀.tag z.2) z.1.1 y
    ⟨hi,(hz.space.trans hy).mono hr,(spine_zero.mp hu.center).spine ℓ.base_pos,
      hu,I.occupied (h₁.trans_le he),unlocked⟩
  exact he.trans ((sub_le_iff_le_add'.mp (abs_le.mp hh).2))

end Stack
end Atlas
end Mott
