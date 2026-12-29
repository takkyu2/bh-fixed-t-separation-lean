module

public import Sweep.RewindLight

/-! # Crossing the zeroth row by using the preceding strip -/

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


omit [Fintype ι] in
theorem name_tag (B₀ : Stack ι (Fin m) p N M H) (j : Fin m) (i : Fin (M+1)) (y : Point) :
    B₀.tag ((B₀.atlas j).mark i y).2 = j := B₀.assign _ _

omit [Fintype ι] in
theorem column_back (hm : 0 < M) (hy : Safe H (32*ℓ.B) (B₀.localTree ℓ A₀ P c j 0) y) (i : Fin (M+1)) :
    B₀.node ((B₀.atlas j).mark i y) = (j.val,parent H y) := by
  obtain ⟨h₁,h₂⟩ := useful_iff.mp hy.center
  have ht := (accepted h₂) h₁
  rw [node,region,homeAt,name_tag]
  let l : Fin (M+1) := ⟨1,by omega⟩
  have hl : l ≠ 0 := fun hh => by have := congrArg Fin.val hh; simp [l] at this
  rw [((ht l hl).sound.label ((mem_tiles ℓ.width).mpr rfl) i).1]

theorem upstream (hu : i = 0) (hz : 0 < h) (hh : h ≤ I.outflow ((B₀.atlas j).mark i y))
    (he : (B₀.atlas j).mark i y ≠ z₀) :
    ∃ v, B₀.machine.Leads v ((B₀.atlas j).mark i y) ∧ v.1 = terminal N M ∧ h ≤ I.outflow v := by
  subst i
  let u := (B₀.atlas j).mark 0 y
  have hn : u ∉ P := by
    intro hp
    have hq := I.pin hp
    rw [flag_zero (show u ∉ (pulse z₀).starts from mt mem_singleton.mp he)] at hq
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
  (hg : ∀ j, (B₀.atlas j).OpenGround ℓ (pulse z₀) P c (B₀.localTree ℓ A₀ P c j))
  (hs : SafeAt m 1 15 (B₀.fullTree ℓ A₀ P c 0) o)
  (hw : 33*ℓ.B ≤ H) (hm : 0 < M)


include hf hg hs hw hm

theorem nonzero_hot (hz : Within m R o (B₀.node z)) (hr : R+1 ≤ 15)
    (hh : h ≤ I.outflow z) (hp : 0 < h) (hi : z.1.1 ≠ 0) :
    ∃ w, Near (R+1) o.2 w.2 ∧ hot ℓ A₀ I h w := by
  obtain ⟨y,hy,hu,he⟩ := rewind_light I hf hg hs hw hm hz hr
  have ht := hh.trans he
  have ha := (spine_zero.mp hu.center).spine ℓ.base_pos
  refine ⟨((B₀.tag z.2).val,parent H y),hz.space.trans hy,_,rfl,card_pos.mpr ?_⟩
  exact ⟨z.1.1,mem_filter.mpr ⟨mem_univ _,hi,y,rfl,⟨ha,hu,I.occupied (hp.trans_le ht),pulse_free⟩,ht⟩⟩

theorem nearby_hot (hp : 0 < h)
    (ha : B₀.openAt (B₀.fullTree ℓ A₀ P c) I.outflow h o) :
    ∃ w, Near 12 o.2 w.2 ∧ (hot ℓ A₀ I h w ∨ w.2 = B₀.region z₀) := by
  obtain ⟨z,hz,he⟩ := ha hs
  by_cases hi : z.1.1 = 0
  swap
  · obtain ⟨w,hw',ht⟩ := nonzero_hot I hf hg hs hw hm hz (by decide) he hp hi
    exact ⟨w,hw'.mono (by decide),.inl ht⟩
  obtain ⟨y,hy,hu,hh⟩ := rewind_light I hf hg hs hw hm hz (by decide)
  let u := (B₀.atlas (B₀.tag z.2)).mark z.1.1 y
  have hn : Within m 2 o (B₀.node u) := by
    rw [show B₀.node u = _ from column_back hm hu _]
    exact hz.trans (spatial _ hy)
  rcases eq_or_ne u z₀ with huv|huv
  · exact ⟨B₀.node u,hn.space.mono (by decide),.inr (congrArg B₀.region huv)⟩
  obtain ⟨v,hl,hv,hh'⟩ := upstream I hi hp (he.trans hh) huv
  have hv' := hn.trans (hf.arrival tree_base hl hs hn (by decide)).symm
  have hv₁ : v.1.1 ≠ 0 := by
    rw [hv]
    exact fun he => hm.ne' (congrArg Fin.val he)
  obtain ⟨w,hw',ht⟩ := nonzero_hot I hf hg hs hw hm hv' (by decide) hh' hp hv₁
  exact ⟨w,hw'.mono (by decide),.inl ht⟩

end Stack
end Atlas
end Mott
