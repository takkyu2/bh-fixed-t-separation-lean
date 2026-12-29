module

public import Sweep.Stack

/-! # Following independent backward inspections in many strips -/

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



variable {κ : Type} {j : κ} {D : Switches ι (Port p N M)}
  {A₀ : κ → Point → Prop} {ε δ q : ℝ}


namespace Stack
variable {B₀ : Stack ι κ p N M H}
variable (ht : B₀.Trials ℓ A₀ T) (ha : ∀ j X, A₀ j X → (B₀.atlas j).OpenSound ℓ.B X)
  (hl : Late C S T) (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (B₀.survey ℓ C S T) B₀.machine P c)

include ht ha hl hr

theorem Trials.fresh (hz : z ∈ B₀.take T j) : I.Fresh z ((C+S)*(N+1)) := by
  let F := B₀.atlas j
  have h := ht j
  have hs := ha j _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center (h.listed z hz) rfl ℓ.width
  refine hs.view.fresh (hl z (B₀.underlying j hz)).le hs.speed (hu.mono hr.full) hr.short he' ?_ I
  intro v hv t ht'
  let w := (t,F.seats (F.box z) v)
  have hw : w ∈ B₀.take T j := mem_filter.mpr ⟨ht',B₀.assign _ _⟩
  have hv' : F.loc w = venue H (F.box z) v :=
    hs.read v (hu.shift (by have := hr.full; omega))
  have hn : Near ((C+S)*ℓ.B) (F.loc z) (F.loc w) := by
    rw [hv',← he]
    exact Interior_near hu hv (by have := hr.full; omega)
  have hq := h.same z hz w hw (close_box ℓ.width hn (by have := hr.full; omega))
  exact Prod.ext hq (h.listed w hw).cut

theorem Trials.fresh_all (z : Port p N M) (hz : z ∈ T) :
    I.Fresh z ((B₀.survey ℓ C S T).length (B₀.machine.run c) z) := by
  have hb := (B₀.survey ℓ C S T).bound (B₀.machine.run c) z
  exact fun a hj hd => ht.fresh ha hl hr I (B₀.component hz) a hj
    (hd.trans (Nat.mul_le_mul_right _ (hb.trans (Nat.le_add_right _ _))))

theorem Trials.many (hz : z ∈ B₀.take T j) (hi : 0 < I.inflow z)
    (hf : (B₀.atlas j).reached ℓ C S z c) (hg : ℓ.trace G ((B₀.atlas j).box z)) :
    S ≤ (openRows (F := B₀.atlas j) ℓ I G ((B₀.atlas j).box z) (I.inflow z)).card := by
  let F := B₀.atlas j
  have h := ht j
  have late := Trials.late (B₀ := B₀) hl j
  let Y := F.search ℓ.B C S (B₀.take T j)
  let v := back (F.machine.run c) z (Y.length (F.machine.run c) z)
  obtain ⟨hv,hd⟩ := hf.stop hz h.oncuts
  have hs := ha j _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center hv hd.owner ℓ.width
  have hvlate : S < v.1.1.val := late_stop (ℓ := ℓ) (C := C) (S := S) (late z hz) hz h.oncuts F c
  let f := fun j : ℕ => v.1.1 - (↑(j+1) : Fin (M+1))
  have hinj := distinct_rows (by have := hr.short; omega : S < M+1) v.1.1
  refine le_trans (b := ((range S).image f).card) ?_ (card_le_card ?_)
  · rw [card_image_of_injOn hinj,card_range]
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
  have he'' : back (B₀.machine.run c) z ((B₀.survey ℓ C S T).length (B₀.machine.run c) z) =
      (cut N v.1.1,F.seats (F.box z) u) := by rw [B₀.length hz]; exact he'
  obtain ⟨w,hw,hk,hw'⟩ := I.open_peak (B₀.underlying _ hz) hi rfl (ht.fresh ha hl hr I hz)
    (ht.fresh_all ha hl hr I) hvlate.le hs.view hs.speed (hu.mono hr.last) he''
    (Nat.succ_pos j) (mem_range.mp hj) le_rfl
  have hn := Interior_near (X := F.box z) hu hw (by have := hr.last; omega)
  rw [he] at hn
  have hq := hd.shift hn (d := 32*ℓ.B) le_rfl
  refine mem_filter.mpr ⟨mem_univ _,?_,venue H (F.box z) w,hq.owner,⟨?_,?_,hk⟩,hw'⟩
  · intro heq
    have eqv := congrArg Fin.val heq
    change (v.1.1 - (↑(j+1) : Fin (M+1))).val = 0 at eqv
    rw [earlier_cut (show j+1 < v.1.1.val from lt_of_le_of_lt (mem_range.mp hj) hvlate)] at eqv
    have := mem_range.mp hj; omega
  · rwa [hq.owner]
  exact hq.safe (Inside.bottom hg)


end Stack
end Atlas
end Mott
