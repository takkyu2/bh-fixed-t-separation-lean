module

public import Sweep.DyeRow

/-! # One local component through all the clear spatial and temporal sections -/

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


def fullShade (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (f : Port p N M → ℝ) (j : Fin m) (i : Fin (M+1)) :=
  if i = 0 then B₀.shadeAt ℓ A₀ P c f ((finRotate _).symm j) (Fin.last M)
  else B₀.shadeAt ℓ A₀ P c f j i

variable (ha : B₀.planted ℓ A₀ P c) (hf : B₀.painted ℓ P c f)
  (hs : B₀.shelteredAt ℓ A₀ P c o) (hx : ample ℓ x)

include ha hf

include hs in
theorem planted.read_all (hz : Within m R o (B₀.node z)) (hr : R+3 ≤ 12)
    (hl : Live (B₀.machine.run c) P z) :
    f z = B₀.fullShade ℓ A₀ P c f (B₀.tag z.2) z.1.1 := by
  rw [fullShade]
  split
  next hi =>
    have h₀ := ha
    obtain ⟨hp,_,hw,hm,_⟩ := h₀
    obtain ⟨y,hy,hg,hq,he⟩ := hf.rewind hp hw hm hs hz (by omega) hl
    have hv : Within m (R+1) o (B₀.node ((B₀.atlas (B₀.tag z.2)).mark z.1.1 y)) := by
      rw [column_back hm hg]
      exact hz.trans (spatial _ hy)
    obtain ⟨w,hw',hu,hh⟩ := ha.prior hf hs hv (by omega) (i := Fin.last M)
      (by rw [finRotate_last,hi]; rfl) hq
    have hi' : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
    have ht := ha.read hf hs hw' (by omega) hu (show Fin.last M ≠ 0 from hi')
    rw [← hh.trans he,ht,name_tag,name_tag,tagBefore,ite_eq_left rfl]
    rfl
  next hi => exact ha.read hf hs hz (by omega) hl hi

include hx

theorem planted.slide (j : Fin m) (u : Fin M) :
    B₀.fullShade ℓ A₀ P c f j u.succ = B₀.fullShade ℓ A₀ P c f j u.castSucc := by
  obtain ⟨o,ho,_,hs⟩ := ha.on_strip hx j
  obtain ⟨z,hz,hl,hc,hj,he⟩ := ha.sample hf hs ho (Fin.succ_ne_zero u)
  obtain ⟨y,hy,hq,hw⟩ := ha.prior hf hs hz (by decide) (i := u.castSucc)
    (by rw [rotate_mid,hc]) hl
  have ht := ha.read_all hf hs hy (by decide) hq
  rw [name_tag,tagBefore,ite_eq_right (Fin.castSucc_ne_last u),hj] at ht
  rw [tagBefore,ite_eq_right (Fin.castSucc_ne_last u),hj] at hw
  rw [fullShade,ite_eq_right (Fin.succ_ne_zero u),← he,← hw,ht]
  rfl

theorem planted.row_equal (j : Fin m) (i : Fin (M+1)) :
    B₀.fullShade ℓ A₀ P c f j i = B₀.fullShade ℓ A₀ P c f j 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ u ih => exact (ha.slide hf hx j u).trans ih

theorem planted.time_equal (j a : Fin m) :
    B₀.fullShade ℓ A₀ P c f j 0 = B₀.fullShade ℓ A₀ P c f a 0 := by
  let g := fun j => B₀.fullShade ℓ A₀ P c f j 0
  have ht (j) : g (finRotate m j) ≤ g j + 0 := by
    have hm := ha.2.2.2.1
    have hi : Fin.last M ≠ 0 := fun h => hm.ne' (congrArg Fin.val h)
    rw [add_zero,show g j = _ from (ha.row_equal hf hx j (Fin.last M)).symm]
    simp only [g,fullShade,↓reduceIte,symm_apply_apply,ite_eq_right hi,le_rfl]
  have he (b e) : g b ≤ g e := by
    simpa using circle_rise e g ht le_rfl b
  exact le_antisymm (he j a) (he a j)

include hs in
theorem planted.unique (hz : Within m R o (B₀.node z)) (hr : R+3 ≤ 12)
    (hl : Live (B₀.machine.run c) P z) (j : Fin m) :
    f z = B₀.fullShade ℓ A₀ P c f j 0 :=
  (ha.read_all hf hs hz hr hl).trans ((ha.row_equal hf hx _ _).trans (ha.time_equal hf hx _ _))

end Stack
end Atlas
end Mott
