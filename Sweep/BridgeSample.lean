module

public import Sweep.Shuffle

/-! # Reassigning an actual physical sample without changing its spatial average -/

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
open Samplers

def Layout.innerDraw (ℓ : Layout H) (A : Point → Prop) (u : Occ (Site L) p)
    (N : ℕ) (i : Fin (M+1)) (l j : ℕ) (w : ℓ.Index l × Site (ℓ.sideAt j)) :=
  draw u (ℓ.gather A) (sectionAt (cut N i)) (ℓ.sample L l j w)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem shuffle (hd : ℓ.Density l j) (hi : i.val = 1) (c : Toss ι) :
    ∃ (x : ℓ.Index l × Site (ℓ.sideAt j) → ℓ.Offset l j → Site L) (good : Site L → Prop),
      Strata (ℓ.area L l) x ∧ (∀ s, good s → number u s = 1) ∧
      discarded (ℓ.area L l) good = discarded (ℓ.area L l) (ℓ.gather A) ∧
      ∀ w, (draw u good (sectionAt (0,0)) (x w)).image (⇑(F.machine.run c ^ (N+1))) =
        ℓ.innerDraw A u N i l j w := by
  choose ρ hn he using h.shuffle_one hd hi c
  let X := Strata.permuted (ℓ.sample L l j) ρ
  have hs := h.zone.strata hd.fits hd.sub
  have hs' := hs.permute ρ
  obtain ⟨good,hg,hg'⟩ := hs.reindex ρ (ℓ.gather A)
  refine ⟨X,good,hs',?_,hs.discarded_eq hs' hg,?_⟩
  · intro s hh
    obtain ⟨⟨I,w⟩,v,hv,rfl⟩ := hg' s hh
    exact hn I v w hv
  intro w
  have eq (v) (hv : ℓ.gather A (ℓ.sample L l j w v)) :
      (F.machine.run c ^ (N+1)) (sectionAt (0,0) (resident u (X w v))) =
        sectionAt (cut N i) (resident u (ℓ.sample L l j w v)) := by
    rw [← Equiv.eq_symm_apply]
    have ht := he w.1 v w.2 hv
    rw [back,show (F.machine.run c).symm = (F.machine.run c)⁻¹ from rfl,inv_pow] at ht
    exact ht.symm
  ext z
  rw [Layout.innerDraw,mem_image,mem_draw]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_draw.mp ha
    have hh := (hg _ _).mp hv
    exact ⟨v,hh,(eq v hh).symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,mem_draw.mpr ⟨v,(hg w v).mpr hv,rfl⟩,eq v hv⟩

end Strip
end Atlas
end Mott

