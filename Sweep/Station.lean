module

public import Sweep.CylinderRare
public import Sweep.Canopy

/-! # Moving the auxiliary cut to any seed of the spatial hierarchy -/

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


variable [Fintype ι] {Q : Finset (Port p N M)}
  {D : ℕ}

def Station (B₀ B₁ : Stack ι (Fin m) p N M H) (e : Perm (Port p N M)) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (Q : Finset (Port p N M)) :=
  OnCuts Q ∧ ∀ j, ∃ U, Seed ℓ (A₀ j) U ∧ Both (B₀.atlas j) (B₁.atlas j) e U Q

variable (h : Duplex B₀ B₁ e ℓ A₀ C S ε P) (hs : Station B₀ B₁ e ℓ A₀ Q)

namespace Duplex
include h hs

theorem station_returns (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T)
    (hl : Late C S T) (hd : Disjoint T Q) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (B₀.machine.run c) (T ∪ Q) z ∈ T) ≤
      T.card * ε^4 := by
  let graphs j := (B₀.atlas j).strip_forest ℓ (A₀ j) (T ∪ Q)
  have hc := h.costs
  have ho := union_cuts ht.cuts hs.1
  refine le_trans (ht.returns (fun j => (h.front j).sound) hl hc.rows
    subset_union_left (pow_pos hc.positive 5) hc.duration hc.price
    (graphs := graphs) (δ := ε^6+9*ε^15) ?_)
    (mul_le_mul_of_nonneg_left hc.quartic (Nat.cast_nonneg _))
  intro z hz
  let j := B₀.tag z.2
  obtain ⟨U,hu,he⟩ := hs.2 j
  have hv := paired_avoid hc hu h.long (h.inside j) (h.front j) (h.rear j)
    (he.increase (T := T)) ho
  exact (h.front j).pass_bound hc hv hu (ht j)
    (Trials.late hl j) ho (he.1.trans subset_union_right)
    (Disjoint.mono (B₀.underlying j) he.1 hd) (B₀.component hz)

theorem station_late (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hl : Late C S T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (B₀.machine.run c) Q z) ≤ ε^T.card := by
  by_cases hd : Disjoint T Q
  · exact B₀.machine.avoid (fair _) hd h.costs.positive (h.station_returns hs ht hl hd)
  obtain ⟨z,hz,hp⟩ := not_disjoint_iff.mp hd
  rw [event_none (fun c hh => hh z hz ⟨z,hp,.rfl⟩)]
  exact pow_nonneg h.costs.positive.le _

theorem other_side (j : Fin m) : Duplex B₁ B₀ e⁻¹ ℓ A₀ C S ε (P.image e) ∧
    Station B₁ B₀ e⁻¹ ℓ A₀ (Q.image e) := by
  refine ⟨⟨h.costs,h.long,(h.inside j).cuts h.cuts,fun i => (h.inside i).symm,
    h.rear,h.front,fun i => (h.gates i).flip⟩,(h.inside j).cuts hs.1,?_⟩
  intro i
  obtain ⟨U,hu,hb⟩ := hs.2 i
  exact ⟨U,hu,hb.flip⟩

theorem station_avoid (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hi : InStrip T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (B₀.machine.run c) Q z) ≤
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
      ((h.station_late hs (ht.sub hV) hl).trans (pow_le_pow_of_le_one hε hε' hL))
  have hI : InStrip R := fun _ hz => hi _ (hR hz)
  have hl := h.late (ht.sub hR) hI (fun _ hz => le_of_not_gt (mem_filter.mp hz).2)
  obtain ⟨z,_⟩ := card_pos.mp (show 0 < R.card by omega)
  refine ((fair ι).law.event_mono ?_).trans
    (((h.other_side hs (B₀.tag z.2)).1.station_late (h.other_side hs (B₀.tag z.2)).2 (h.trial (ht.sub hR) hI) hl).trans
      (pow_le_pow_of_le_one hε hε' ?_))
  · intro c _ hh v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact fun ha => hh u (hR hu) (((h.inside (B₀.tag u.2)).live _ _).mp ha)
  rw [card_image_of_injective _ e.injective]; omega

end Duplex

end Stack
end Atlas
end Mott
