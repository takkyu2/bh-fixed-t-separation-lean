module

public import Sweep.StackBill
public import Mott.Harbor

/-! # Simultaneous avoidance of sparse sets spread over many strips -/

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


structure Guard (B₀ : Stack ι κ p N M H) (ℓ : Layout H) (A₀ : κ → Point → Prop)
    (C S : ℕ) (ε : ℝ) (P : Finset (Port p N M)) : Prop where
  costs : Costs ℓ M C S ε
  long : 2*(C+S) ≤ M
  cuts : OnCuts P
  front : ∀ j, (B₀.atlas j).OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε
  rest : ∀ j, ∃ F' e, Twin (B₀.atlas j) F' e ∧
    F'.OpenSeason ℓ (ℓ.useful (A₀ j)) C S ε ∧ Both (B₀.atlas j) F' e (basin ℓ (A₀ j)) P

namespace Guard
variable (h : B₀.Guard ℓ A₀ C S ε P)
include h

theorem larger (hp : P ⊆ T) (ho : OnCuts T) : B₀.Guard ℓ A₀ C S ε T := by
  refine ⟨h.costs,h.long,ho,h.front,fun j => ?_⟩
  obtain ⟨F',e,h₁,h₂,h₃,h₄⟩ := h.rest j
  exact ⟨F',e,h₁,h₂,h₃.trans hp,h₄.trans (image_mono _ hp)⟩

theorem fixed (j : κ) : (B₀.atlas j).largePins ℓ (A₀ j) ⊆ P := by
  obtain ⟨_,_,_,_,hp,_⟩ := h.rest j
  exact hp

theorem interior (j : κ) :
    (B₀.atlas j).InteriorAvoid ℓ (ℓ.useful (A₀ j)) ε P := by
  obtain ⟨F',e,he,hg,h₁,h₂⟩ := h.rest j
  intro T ht hi hd
  rcases eq_empty_or_nonempty T with rfl|⟨z,hz⟩
  · norm_num; exact ((fair ι).law.event_le _).trans_eq (fair ι).total
  have ho : ℓ.occupied (A₀ j) := ⟨_,ht.use _ hz⟩
  have hs : Both (B₀.atlas j) F' e (reservoir ℓ (A₀ j)) P :=
    ⟨(pin_mono (reservoir_sub _ _)).trans h₁,(pin_mono (reservoir_sub _ _)).trans h₂⟩
  exact paired_avoid h.costs ho.seed h.long he (h.front j) hg hs h.cuts T ht hi hd

variable [Fintype κ]

theorem returns (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T)
    (hl : Late C S T) (hd : Disjoint T P) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (B₀.machine.run c) (T ∪ P) z ∈ T) ≤
      T.card * ε^4 := by
  let graphs j := (B₀.atlas j).strip_forest ℓ (A₀ j) (T ∪ P)
  have hc := h.costs
  have ho := union_cuts ht.cuts h.cuts
  have g := h.larger subset_union_right ho
  refine le_trans (ht.returns (fun j => (h.front j).sound) hl hc.rows
    subset_union_left (pow_pos hc.positive 5) hc.duration hc.price
    (graphs := graphs) (δ := ε^6+9*ε^15) ?_)
    (mul_le_mul_of_nonneg_left hc.quartic (Nat.cast_nonneg _))
  intro z hz
  let j := B₀.tag z.2
  have hu : ℓ.occupied (A₀ j) := ⟨_,(ht j).use z (B₀.component hz)⟩
  have he := ((B₀.atlas j).pins_sub ℓ (A₀ j)).trans (h.fixed j)
  exact (h.front j).pass_bound hc (g.interior j) hu.seed (ht j)
    (Trials.late hl j) ho (he.trans subset_union_right)
    (Disjoint.mono (B₀.underlying j) he hd) (B₀.component hz)

theorem avoid (ht : B₀.Trials ℓ (fun j => ℓ.useful (A₀ j)) T) (hl : Late C S T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (B₀.machine.run c) P z) ≤ ε^T.card := by
  by_cases hd : Disjoint T P
  · exact B₀.machine.avoid (fair _) hd h.costs.positive (h.returns ht hl hd)
  obtain ⟨z,hz,hp⟩ := not_disjoint_iff.mp hd
  rw [event_none (fun c hh => hh z hz ⟨z,hp,.rfl⟩)]
  exact pow_nonneg h.costs.positive.le _

end Guard
end Stack
end Atlas
end Mott
