module

public import Sweep.CoreLoss

/-! # Completion of a partial backward map inside every stratum -/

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


variable {j : ℕ}

def slot (u : Occ (Site L) p) (i : Fin (M+1)) (s : Site L) : Port p N M :=
  sectionAt (cut N i) (resident u s)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem go_back (hs : ℓ.gather A s) (hi : i.val = 1) (c : Toss ι) :
    ∃ y, parent H y = parent H (coords s) ∧ number u (wrap L y) = 1 ∧
      back (F.machine.run c) (slot u i s) (N+1) = slot u 0 (wrap L y) := by
  obtain ⟨y,hy,hb⟩ := h.interior hs.1.1 (Layout.core_deep hs.2) i hi c
  have hv : ℓ.useful A (parent H y) := by rw [hy]; exact hs.1.1
  have hx : y ∈ ℓ.plot := Layout.plot_bottom.mpr hv.1
  refine ⟨y,hy,h.only _ (by rwa [h.zone.unwrap hx]),?_⟩
  rw [mark,h.name,wrap_coords,mark,h.name] at hb
  exact hb

theorem stratum_back (hd : ℓ.Density l j) (hi : i.val = 1) (c : Toss ι)
    (I : ℓ.Index l) (v : ℓ.Offset l j) (w : Site (ℓ.sideAt j))
    (hs : ℓ.gather A (ℓ.site L l j I v w)) :
    ∃ w' : Site (ℓ.sideAt j), number u (ℓ.site L l j I v w') = 1 ∧
      back (F.machine.run c) (slot u i (ℓ.site L l j I v w)) (N+1) =
        slot u 0 (ℓ.site L l j I v w') := by
  obtain ⟨y,hy,hn,he⟩ := h.go_back hs hi c
  have hp : parent (ℓ.sideAt j) y = ℓ.sub l j I v := by
    rw [Layout.sideAt,parent_mul,hy,← parent_mul,h.zone.site_coords hd.fits hd.sub]
    exact parent_child _ _
  refine ⟨digit (ℓ.side_pos j) y,?_⟩
  rw [Layout.site,inside,← hp,child_parent]
  exact ⟨hn,he⟩

set_option maxHeartbeats 800000 in
theorem shuffle_one (hd : ℓ.Density l j) (hi : i.val = 1) (c : Toss ι)
    (I : ℓ.Index l) (v : ℓ.Offset l j) :
    ∃ ρ : Perm (Site (ℓ.sideAt j)), ∀ w, ℓ.gather A (ℓ.site L l j I v w) →
      number u (ℓ.site L l j I v (ρ w)) = 1 ∧
      back (F.machine.run c) (slot u i (ℓ.site L l j I v w)) (N+1) =
        slot u 0 (ℓ.site L l j I v (ρ w)) := by
  let W := {w : Site (ℓ.sideAt j) // ℓ.gather A (ℓ.site L l j I v w)}
  choose f hf he using fun w : W => h.stratum_back hd hi c I v w.val w.property
  have hinj : Function.Injective f := by
    intro a b hab
    have he₁ := he a
    rw [hab] at he₁
    have hh := back_injective (F.machine.run c) (N+1) (he₁.trans (he b).symm)
    have hh' : resident u (ℓ.site L l j I v a.val) = resident u (ℓ.site L l j I v b.val) :=
      congrArg Prod.snd hh
    have hm := congrArg (place u) hh'
    rw [place_resident (h.only _ a.property.1.1),place_resident (h.only _ b.property.1.1)] at hm
    exact Subtype.ext (h.zone.site_inj hd.fits hd.sub hm).2.2
  obtain ⟨ρ,hρ⟩ := Perm.exists_extending_pair (fun w : W => w.val) f
    Subtype.val_injective hinj
  refine ⟨ρ,fun w hw => ?_⟩
  rw [show ρ w = f ⟨w,hw⟩ from hρ ⟨w,hw⟩]
  exact ⟨hf ⟨w,hw⟩,he ⟨w,hw⟩⟩

end Strip
end Atlas
end Mott

