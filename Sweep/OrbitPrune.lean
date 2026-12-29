module

public import Sweep.OrbitBound
public import Mott.Resize
public import Mott.CellAtlas

/-! # Restrict the actual stack to a smaller cell, with a new set of pins -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder


namespace Layout

variable {l : ℕ}

def crop (ℓ : Layout H) (he : n ≤ l) (i : ℓ.Index l) : Layout H :=
  { ℓ.resize he with o := ℓ.root l i }

theorem crop_subset (hl : l ≤ ℓ.d) (he : n ≤ l) (i : ℓ.Index l) :
    (ℓ.crop he i).blocks ⊆ ℓ.blocks := by
  have hu := tiles_subset (pow_pos ℓ.base_pos l) (pow_pos ℓ.base_pos _) (ℓ.root_mem l i)
  rw [← pow_add,Nat.add_sub_of_le hl] at hu
  exact hu

theorem zoned.crop (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (he : n ≤ l) (i : ℓ.Index l) :
    (ℓ.crop he i).zoned L :=
  fun _ hx => hz _ (crop_subset hl he i hx)

end Layout

variable {l : ℕ}

theorem OpenSeason.crop [Fintype ι] {ε : ℝ} (hf : F.OpenSeason ℓ (ℓ.useful A) C S ε)
    (he : n ≤ l) (i : ℓ.Index l) :
    F.OpenSeason (ℓ.crop he i) ((ℓ.crop he i).useful (ℓ.useful A)) C S ε :=
  ⟨hf.crowded, fun _ hx => hf.sound _ (accepted hx),
    fun _ hx _ hy => hf.disjoint _ (accepted hx) _ (accepted hy),
    fun _ hx => hf.forward _ (accepted hx),
    fun _ hz hi hx => hf.backward _ hz hi (accepted hx)⟩

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε : ℝ}
  {q : ℕ} {u : Occ (Site L) q} {σ : Toss ι → Wiring q} {Z₀ : Fin q ↪ Port p N M}
  [Fintype ι] [NeZero L]

theorem Realized.crop (h : Realized B₀ B₁ e ℓ A₀ u σ C S ε P Z₀)
    (hl : l ≤ ℓ.d) (he : n ≤ l)
    (ht : upperLoss ℓ.b l n 1 (ε^15) ≤ ε^15) (i : ℓ.Index l) :
    ∃ Q, Realized B₀ B₁ e (ℓ.crop he i) (fun j => ℓ.useful (A₀ j)) u σ C S ε Q Z₀ := by
  have hc := h.both.costs
  have hc' : Costs (ℓ.crop he i) M C S ε := ⟨hc.positive,hc.small,hc.spatial,hc.forks,
    hc.crowded,⟨hc.rows.short,hc.rows.inside⟩,hc.duration,hc.price,ht⟩
  obtain ⟨Q,hQ,hs⟩ := book_pins (B₀ := B₀) (B₁ := B₁) (A₀ := fun j => ℓ.useful (A₀ j))
    hc' h.both.long h.both.inside (fun j => (h.both.front j).crop he i)
    (fun j => (h.both.rear j).crop he i)
  refine ⟨Q,hQ,?_,⟨h.line.clock,fun z hz => h.line.listed z (accepted hz),?_⟩,hs,
    h.zone.crop hl he i,h.cut,h.home,h.period,h.start_pos,h.section_exact,h.tags⟩
  · exact fun j k hj _ hx _ hy => h.different j k hj _ (accepted hx) _ (accepted hy)
  · intro z v hz D hD
    refine h.line.barrier z v hz D ⟨fun X hx => Layout.crop_subset hl he i (hD.1 X hx),?_⟩
    intro X Y hx hy hn
    exact ⟨accepted (hD.2 X Y hx hy hn).1,accepted (hD.2 X Y hx hy hn).2⟩

end Stack
end Atlas
end Mott
