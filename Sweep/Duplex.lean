module

public import Sweep.StackAvoid

/-! # Two orientations for joint interior observations -/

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

variable [Fintype ι] {B₀ : Stack ι κ p N M H}


structure Duplex (B₀ B₁ : Stack ι κ p N M H) (e : Perm (Port p N M))
    (ℓ : Layout H) (A₀ : κ → Point → Prop) (C S : ℕ) (ε : ℝ)
    (P : Finset (Port p N M)) : Prop where
  costs : Costs ℓ M C S ε
  long : 2*(C+S) ≤ M
  cuts : OnCuts P
  inside : ∀ j, Twin (B₀.atlas j) (B₁.atlas j) e
  front : ∀ j, (B₀.atlas j).OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε
  rear : ∀ j, (B₁.atlas j).OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε
  gates : ∀ j, Both (B₀.atlas j) (B₁.atlas j) e (basin ℓ (A₀ j)) P

namespace Duplex
variable {B₁ : Stack ι κ p N M H} {e : Perm (Port p N M)}
  (h : Duplex B₀ B₁ e ℓ A₀ C S ε P)
include h

theorem larger (hp : P ⊆ T) (ho : OnCuts T) : Duplex B₀ B₁ e ℓ A₀ C S ε T :=
  ⟨h.costs,h.long,ho,h.inside,h.front,h.rear,fun j =>
    ⟨(h.gates j).1.trans hp,(h.gates j).2.trans (image_mono _ hp)⟩⟩

theorem guard : B₀.Guard ℓ A₀ C S ε P :=
  ⟨h.costs,h.long,h.cuts,h.front,fun j => ⟨_,_,h.inside j,h.rear j,h.gates j⟩⟩

theorem reverse (j : κ) : B₁.Guard ℓ A₀ C S ε (P.image e) :=
  ⟨h.costs,h.long,(h.inside j).cuts h.cuts,h.rear,
    fun k => ⟨_,_,(h.inside k).symm,h.front k,(h.gates k).flip⟩⟩

theorem marked (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hi : InStrip T)
    (hz : z ∈ T) : B₁.tag (e z).2 = B₀.tag z.2 := by
  have he := ((h.inside _).marked ((ht _).listed z (B₀.component hz)) (hi z hz)).1.eq
  rw [he]
  exact B₁.assign _ _

theorem trial (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hi : InStrip T) :
    B₁.Trials ℓ (fun j => ℓ.useful (A₀ j)) (T.image e) := by
  intro j
  refine ((h.inside j).trial (ht j) (fun z hz => hi z (B₀.underlying _ hz))).sub ?_
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,(h.marked ht hi hv).symm.trans hz'⟩,rfl⟩

theorem late (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hi : InStrip T)
    (he : ∀ z ∈ T, z.1.1.val ≤ C+S) :
    Late C S (T.image e) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact (h.inside _).late (ht (B₀.tag v.2)) (fun _ hu => hi _ (B₀.underlying _ hu))
    h.long (fun _ hu => he _ (B₀.underlying _ hu)) _ (mem_image_of_mem e (B₀.component hv))

theorem avoid [Fintype κ] (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hi : InStrip T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (B₀.machine.run c) P z) ≤
      ε^((T.card+1)/2) := by
  let V := T.filter fun z => C+S < z.1.1.val
  let R := T.filter fun z => ¬ C+S < z.1.1.val
  have hV : V ⊆ T := filter_subset _ _
  have hR : R ⊆ T := filter_subset _ _
  have hsum : V.card + R.card = T.card := card_filter_add_card_filter_not _
  have hε := h.costs.positive.le
  have hε' : ε ≤ 1 := by linarith [h.costs.small]
  by_cases hL : (T.card+1)/2 ≤ V.card
  · have hl : Late C S V := fun _ hz => (mem_filter.mp hz).2
    exact ((fair ι).law.event_mono (fun _ _ hh z hz => hh z (hV hz))).trans
      ((h.guard.avoid (ht.sub hV) hl).trans (pow_le_pow_of_le_one hε hε' hL))
  have hI : InStrip R := fun _ hz => hi _ (hR hz)
  have hl := h.late (ht.sub hR) hI (fun _ hz => le_of_not_gt (mem_filter.mp hz).2)
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < R.card by omega)
  refine ((fair ι).law.event_mono ?_).trans
    (((h.reverse (B₀.tag z.2)).avoid (h.trial (ht.sub hR) hI) hl).trans
      (pow_le_pow_of_le_one hε hε' ?_))
  · intro c _ hh v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact fun ha => hh u (hR hu) (((h.inside (B₀.tag u.2)).live _ _).mp ha)
  rw [card_image_of_injective _ e.injective]; omega

end Duplex
end Stack
end Atlas
end Mott
