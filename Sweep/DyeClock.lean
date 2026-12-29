module

public import Sweep.DyeBack
public import Sweep.StationRoof

/-! # Synchronizing the local component indicators across consecutive time rows -/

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


def planted (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι) :=
  B₀.Passage ℓ A₀ ∧ B₀.OrderedTags ∧ 33*ℓ.B ≤ H ∧ 0 < M ∧
    m ≤ ℓ.b^ℓ.n ∧ canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀) ∧
    canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (B₀.FailureTest ℓ A₀ P c))

def shelteredAt (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι) :=
  SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0)

variable (ha : B₀.planted ℓ A₀ P c) (hf : B₀.painted ℓ P c f)
  (hs : B₀.shelteredAt ℓ A₀ P c o)

include ha hf hs

theorem planted.read (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15)
    (hl : Live (B₀.machine.run c) P z) (hi : z.1.1 ≠ 0) :
    f z = B₀.shadeAt ℓ A₀ P c f (B₀.tag z.2) z.1.1 := by
  obtain ⟨hp,_,hw,hm,_⟩ := ha
  obtain ⟨_,_,hg,hq,he⟩ := hf.rewind hp hw hm hs hz hr hl
  exact he.symm.trans (hf.value hm hi hg hq)

theorem planted.prior (hz : Within m R o (B₀.node z)) (hr : R+2 ≤ 12)
    (hc : z.1 = cut N (finRotate _ i)) (hl : Live (B₀.machine.run c) P z) :
    ∃ y, Within m (R+2) o (B₀.node ((B₀.atlas (tagBefore (B₀.tag z.2) i)).mark i y)) ∧
      Live (B₀.machine.run c) P ((B₀.atlas (tagBefore (B₀.tag z.2) i)).mark i y) ∧
      f ((B₀.atlas (tagBefore (B₀.tag z.2) i)).mark i y) = f z := by
  obtain ⟨hp,hsq,hw,hm,_⟩ := ha
  let u := (B₀.machine.run c).symm z
  have hle : B₀.machine.Leads u z := ⟨c,apply_symm_apply _ _⟩
  have hu : Within m (R+1) o (B₀.node u) :=
    hz.trans (hp.arrival tree_base hle hs hz (by omega)).symm
  have hu' : Live (B₀.machine.run c) P u := (live_step _ _ _).mp (by
    rw [show B₀.machine.run c u = z from apply_symm_apply _ _]; exact hl)
  have hh : f u = f z :=
    (hf z (useful_iff.mp (ground_tile hp hs hz (by omega)).1).1.1 hl).2.1
  obtain ⟨y,hy,hg,hq,he⟩ := hf.rewind hp hw hm hs hu (by omega) hu'
  have ht' : u.1 = (i,Fin.last N) := by
    obtain ⟨w,hw'⟩ := hle
    apply (tick N M).injective
    rw [← B₀.clock.phase w u,hw',hc,tick_edge]; rfl
  have hj : tagBefore (B₀.tag z.2) i = B₀.tag u.2 := by
    rw [hsq _ _ hle,ht']
    let : NeZero m := ⟨(Fin.pos (B₀.tag z.2)).ne'⟩
    by_cases h : i = Fin.last M <;> simp [tagBefore,terminal,h]
  rw [hj]
  rw [ht'] at hq he
  exact ⟨y,by rw [column_back hm hg]; exact hu.trans (spatial _ hy),hq,he.trans hh⟩

theorem planted.sample (hj : o.1 = j.val) (hi : i ≠ 0) :
    ∃ z, Within m 1 o (B₀.node z) ∧ Live (B₀.machine.run c) P z ∧
      z.1 = cut N i ∧ B₀.tag z.2 = j ∧ f z = B₀.shadeAt ℓ A₀ P c f j i := by
  obtain ⟨hp,_,hw,hm,_⟩ := ha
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
    simpa only [up_one] using hs _ (hv.mono (by decide))
  have hd := paint_terrain (hf.tiles (A₀ := A₀) hm j) (ℓ := ℓ)
    (fun _ h => strip_forest_fit h i hi)
  obtain ⟨y,hy,hz⟩ := hd.find u (fun t ht => hg t (ht.mono (by omega)))
  have hn : Near 1 o.2 (parent H y) := he ▸ close_box ℓ.width hy (by omega)
  have hu := Safe.shift (A := B₀.localTree ℓ A₀ P c j 0) hg hy
    (show ℓ.B/16+32*ℓ.B ≤ H by omega)
  refine ⟨_,?_,hz.1,rfl,name_tag _ _ _ _,hf.value hm hi hu hz.1⟩
  rw [column_back hm hu]
  exact (show o = (j.val,o.2) from Prod.ext hj rfl).symm ▸ spatial j hn

end Stack
end Atlas
end Mott
