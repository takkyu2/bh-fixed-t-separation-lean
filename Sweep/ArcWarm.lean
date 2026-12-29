module

public import Sweep.SealedRows

/-! # Tracing high values backward without entering the disclosed arc -/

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

def bright (ℓ : Layout H) (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M))
    (I : Current Y B₀.machine Q c) (h : ℝ) (w : Node) :=
  ∃ j : Fin m, j.val = w.1 ∧
    1 ≤ (openRows (F := B₀.atlas j) ℓ I (B₀.localTree ℓ A₀ P c j) w.2 h).card

structure Detached (B₀ : Stack ι (Fin m) p N M H) (P : Finset (Port p N M)) (z₀ : Port p N M)
    (I : Current Y B₀.machine Q c) : Prop where
  shift : ∀ j, (B₀.atlas j).TransferAt c Y (pulse z₀) Q P
  start : Y.starts = {z₀}
  free : ∀ v, 0 < I.outflow v → ¬Y.locked (B₀.machine.run c) v

variable (d0 : Detached B₀ P z₀ I)

include d0 in
theorem up_arc (hu : i = 0) (hz : 0 < h) (hh : h ≤ I.outflow ((B₀.atlas j).mark i y))
    (he : (B₀.atlas j).mark i y ≠ z₀) :
    ∃ v, B₀.machine.Leads v ((B₀.atlas j).mark i y) ∧ v.1 = terminal N M ∧ h ≤ I.outflow v := by
  subst i
  let u := (B₀.atlas j).mark 0 y
  have hn : u ∉ Q := by
    intro hp
    have hq := I.pin hp
    rw [d0.start,flag_zero (show u ∉ ({z₀} : Finset _) from mt mem_singleton.mp he)] at hq
    exact hz.not_ge (hh.trans_eq hq)
  let v := I.path u 1
  have hl : B₀.machine.Leads v u := (I.edge u 0).1
  have ht : v.1 = terminal N M := by
    obtain ⟨w,hw⟩ := hl
    apply (tick N M).injective
    rw [← B₀.clock.phase w v,hw]
    simp [terminal,u,mark,cut]
  exact ⟨v,hl,ht,hh.trans ((I.relay hn).symm.le.trans (I.edge u 0).2.1)⟩

variable (hf : B₀.Passage ℓ A₀)
  (hs : SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) o)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M)

include hf hs hw hm d0

theorem arc_light (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15) :
    ∃ y, Near 1 (B₀.region z) (parent H y) ∧
      Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c (B₀.tag z.2) 0) y ∧
      I.outflow z ≤ I.outflow ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y) := by
  let j := B₀.tag z.2
  have ht := ground_tile hf hs hz (by omega)
  have hd := (strip_forest_fit ht.1)
  let i : Fin (M+1) := ⟨1,by omega⟩
  have hi : i ≠ 0 := fun hh => by have := congrArg Fin.val hh; simp [i] at this
  have hh := ℓ.speed
  obtain ⟨y,hy,ht'⟩ := open_before (F := B₀.atlas j) I (d0.shift j).points (d0.shift j).cuts (hd i hi).sound
    (by omega) ((mem_tiles ℓ.width).mpr rfl) ht.2
  refine ⟨y,close_box ℓ.width hy (by omega),?_,ht'⟩
  intro x hx
  have hu := close_box ℓ.width (hy.trans hx) (by omega)
  have hv := hs _ ((hz.trans (spatial j hu)).mono hr)
  rw [up_one] at hv
  exact tree_cover hv

theorem nonzero_bright (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15)
    (hh : h ≤ I.outflow z) (hp : 0 < h) (hi : z.1.1 ≠ 0) :
    ∃ w, Near (R+1) o.2 w.2 ∧ bright ℓ A₀ P I h w := by
  obtain ⟨y,hy,hu,he⟩ := arc_light I d0 hf hs hw hm hz hr
  have ht := hh.trans he
  have ha := (spine_zero.mp hu.center).spine ℓ.base_pos
  refine ⟨((B₀.tag z.2).val,parent H y),hz.space.trans hy,_,rfl,card_pos.mpr ?_⟩
  exact ⟨z.1.1,mem_filter.mpr ⟨mem_univ _,hi,y,rfl,⟨ha,hu,I.occupied (hp.trans_le ht),d0.free _ (hp.trans_le ht)⟩,ht⟩⟩

theorem nearby_bright (hp : 0 < h)
    (ha : B₀.openAt (B₀.fullTree ℓ A₀ P c) I.outflow h o) :
    ∃ w, Near 12 o.2 w.2 ∧ (bright ℓ A₀ P I h w ∨ w.2 = B₀.region z₀) := by
  obtain ⟨z,hz,he⟩ := ha hs
  by_cases hi : z.1.1 = 0
  swap
  · obtain ⟨w,hw',ht⟩ := nonzero_bright I d0 hf hs hw hm hz (by decide) he hp hi
    exact ⟨w,hw'.mono (by decide),.inl ht⟩
  obtain ⟨y,hy,hu,hh⟩ := arc_light I d0 hf hs hw hm hz (by decide)
  let u := (B₀.atlas (B₀.tag z.2)).mark z.1.1 y
  have hn : Within m 2 o (B₀.node u) := by
    rw [show B₀.node u = _ from column_back hm hu _]
    exact hz.trans (spatial _ hy)
  rcases eq_or_ne u z₀ with huv|huv
  · exact ⟨B₀.node u,hn.space.mono (by decide),.inr (congrArg B₀.region huv)⟩
  obtain ⟨v,hl,hv,hh'⟩ := up_arc I d0 hi hp (he.trans hh) huv
  have hv' := hn.trans (hf.arrival tree_base hl hs hn (by decide)).symm
  have hv₁ : v.1.1 ≠ 0 := by
    rw [hv]
    exact fun he => hm.ne' (congrArg Fin.val he)
  obtain ⟨w,hw',ht⟩ := nonzero_bright I d0 hf hs hw hm hv' (by decide) hh' hp hv₁
  exact ⟨w,hw'.mono (by decide),.inl ht⟩

end Stack
end Atlas
end Mott

