module

public import Sweep.BridgeSample

/-! # A sparse trial on any fixed interior row -/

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

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}

variable {t l : ℕ}


variable {j : ℕ} {w : ℓ.Index l × Site (ℓ.sideAt j)}

omit [Fintype ι] [NeZero p] in
theorem pinned_owner (hs : ∀ X, ℓ.useful A X → F.OpenSound ℓ.B X)
    (hz : z ∈ F.smallPins ℓ A) : F.box z ∈ reservoir ℓ A := by
  obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp (mem_product.mp hx).2
  have ho : ℓ.occupied A := by
    by_contra hn; simp [reservoir,hn] at hX
  rw [((hs X (ho.seed.good _ hX)).label hx i).2.2]
  exact hX

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε) (hd : ℓ.Density l j)
include h

theorem at_slot (hs : number u s = 1) (i : Fin (M+1)) :
    F.Listed (slot u i s) ∧ F.box (slot u i s) = parent H (coords s) := by
  have he : F.loc (slot u i s) = coords s := h.at_home hs
  refine ⟨?_,by rw [box,he]⟩
  rw [Listed,he,mark,h.name,wrap_coords]
  rfl

theorem picked {z : Port p N M} (hz : z ∈ ℓ.innerDraw A u N i l j w) :
    F.Listed z ∧ ℓ.useful A (F.box z) ∧ z.1.1 = i ∧ F.box z ∉ reservoir ℓ A := by
  obtain ⟨v,hv,rfl⟩ := Samplers.mem_draw.mp hz
  obtain ⟨hl,hb⟩ := h.at_slot (h.only _ hv.1.1) i
  exact ⟨hl,by rw [show F.box (sectionAt (cut N i) (resident u (ℓ.sample L l j w v))) = _ from hb]; exact hv.1.1,
    rfl,fun ht => hv.1.2 (hb ▸ ht)⟩

include hd

theorem position {z : Port p N M} (hz : z ∈ ℓ.innerDraw A u N i l j w) :
    ∃ v : ℓ.Offset l j, parent (ℓ.b^j) (F.box z) = ℓ.sub l j w.1 v ∧
      sectionAt (cut N i) (resident u (ℓ.sample L l j w v)) = z := by
  obtain ⟨v,hv,rfl⟩ := Samplers.mem_draw.mp hz
  refine ⟨v,?_,rfl⟩
  rw [show F.box (sectionAt (cut N i) (resident u (ℓ.sample L l j w v))) = _ from (h.at_slot (h.only _ hv.1.1) i).2,Layout.sample,← parent_mul,
    h.zone.site_coords hd.fits hd.sub]
  exact parent_child _ _

theorem sample_inj (i : Fin (M+1)) (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    Set.InjOn (parent (ℓ.b^j) ∘ F.box) (ℓ.innerDraw A u N i l j w) := by
  intro z hz v hv he
  obtain ⟨s,hs,rfl⟩ := h.position hd hz
  obtain ⟨t,ht,rfl⟩ := h.position hd hv
  simp only [Function.comp_apply,hs,ht] at he
  rw [child_inj _ _ he]

theorem trial (i : Fin (M+1)) (w : ℓ.Index l × Site (ℓ.sideAt j)) :
    F.Trial ℓ (ℓ.useful A) (ℓ.innerDraw A u N i l j w) := by
  have hh : (ℓ.innerDraw A u N i l j w).card ≤ (ℓ.b^(l-j))^3 :=
    (Samplers.draw_size u _ _ _).trans_eq (site_card _)
  have hk : 1 ≤ ℓ.K := ℓ.positive
  refine ⟨fun _ hz => (h.picked hz).1,fun _ hz => (h.picked hz).2.1,?_,?_,?_⟩
  · exact fun _ hz _ hv _ => (h.picked hv).2.2.1.trans (h.picked hz).2.2.1.symm
  · rw [hd.count] at hh; exact hh.trans (Nat.le_mul_of_pos_left _ hk)
  exact sparse_strata ℓ.scale ℓ.growth (h.sample_inj hd i w) hh hd.scale (by exact_mod_cast hk)


end Strip
end Atlas
end Mott

