module

public import Sweep.DualField
public import Mott.Conditional

/-! # Conditional strip circuits over the original canonical mesh -/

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

structure Strip (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (u : Occ (Site L) p) (σ : Toss ι → Wiring p) (C S : ℕ) (ε : ℝ) : Prop where
  season : F.OpenSeason ℓ (ℓ.useful A) C S ε
  dual : ∃ F' e, Twin F F' e ∧ F'.OpenSeason ℓ (ℓ.useful A) C S ε
  slack : 2*(C+S) ≤ M
  costs : Costs ℓ M C S ε
  zone : ℓ.zoned L
  home : ∀ i, F.home i = coords (place u i)
  name : ∀ x, F.name x = resident u (wrap L x)
  only : ∀ s, ℓ.useful A (parent H (coords s)) → number u s = 1
  cycle : ∀ c, SectionOf (F.machine.run c) (σ c) (sectionAt (0,0))
  period : ∀ c i, (F.machine.run c ^ ((M+1)*(N+1))) (sectionAt (0,0) i) =
      sectionAt (0,0) (σ c i)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem at_home (hs : number u s = 1) : F.home (resident u s) = coords s := by
  rw [h.home,place_resident hs]

theorem at_origin (hs : number u s = 1) :
    F.Listed (sectionAt (0,0) (resident u s)) ∧
      F.box (sectionAt (0,0) (resident u s)) = parent H (coords s) := by
  have he : F.loc (sectionAt (0,0) (resident u s)) = coords s := h.at_home hs
  refine ⟨?_,by rw [box,he]⟩
  rw [Listed,he,mark,h.name,wrap_coords]
  rfl

end Strip
end Atlas

open Atlas
namespace Book
variable {τ : Type} [DecidableEq τ] [Fintype τ] [NeZero L] [NeZero K] [NeZero (3*H)]
  [NeZero p] {ℓ : Layout H} {A : Point → Prop} {C j k₀ : ℕ} {ε θ : ℝ}

theorem strip (B : Book τ L K n m p d) (g : Garden H L) (α : Stamp N M ≃ τ)
    {π : Reel p n m} (ha : B.Aligned π)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hA : A = ℓ.dual g B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag) :
    ∃ F : Atlas B.Mark p N M H, F.Strip ℓ A (B.chart.profile (0,0))
      (fun c => turn (B.contacts.replace c π)) C S ε := by

  have hx (X) (h : ℓ.useful A X) := accepted h
  obtain ⟨w,hw⟩ := B.prefix_screens g α (A := A) hu (by
    intro X h
    have h' := hx _ h
    rw [hA] at h'
    obtain ⟨z,hz,h₁,h₂⟩ := h' h.1
    exact ⟨z,hz,h₁⟩)
  obtain ⟨v,hv⟩ := B.prefix_screens g ((reflectTime N M).trans α) (A := A) hu (by
    intro X h
    have h' := hx _ h
    rw [hA] at h'
    obtain ⟨z,hz,h₁,h₂⟩ := h' h.1
    exact ⟨z,hz,h₂⟩)
  refine ⟨B.fieldAtlas g α ha w (turn π),
    B.field_season g α ha w (turn π) hu hz hc.rows hh hw,
    ⟨_,_,B.two_fields g α ha w (turn π) v,
      B.field_season g _ ha v (turn π)⁻¹ hu hz hc.rows hh hv⟩,
    hb,hc,hz,fun _ => rfl,fun _ => rfl,?_,
    fun c => B.board_section α ha.follows c ho,fun c => B.board_turn α ha.follows c ho⟩
  intro s h
  have hr := B.shown_prior g w (hz _ h.1) (hw _ h).2
  rw [wrap_coords] at hr
  have ht := B.prior_regular_count hr
  rw [atTime,B.chart.source] at ht
  exact ht

end Book
end Mott

