module

public import Sweep.SyncAgreement

/-! # An aligned realization for the canonical compressed film with explicit constants -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

variable [NeZero p] (hc : B.Framed h)


variable {U : ℕ} (ha : B.Aligned π) (c : Toss B.Mark)

open Wind.Resolvent Atlas.Stack

variable (hu : B.boundedBands h U) [DecidableEq τ] [Fintype τ] (α : Stamp N M ≃ τ)

def engine := (Lane.level (B.panel ha.follows) α).machine (Lane.next k (turn π))

def travelBound (k N M U : ℕ) := travel k (week (k+1) N M) U

include hc hu in
theorem film_aligned {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}
    (he : SectionMap (B.engine ha α) (Lane.initial k N M)
      (fun c => turn (B.contacts.replace c π)) V)
    (ht : ∀ c z, ∃ l < week (k+1) N M,
      ((B.engine ha α).run c ^ l) (Lane.initial k N M (V c z)) = z) :
    AlignedAt (smallCircuit B π) (B.engine ha α) (rowLabel B) (Lane.initial k N M)
      (fun c => turn (B.contacts.replace c π)) (pathLabel B π) V
      (Wind.Resolvent.place B.chart.site (activeFilm B)) (B.stops h π) c (travelBound k N M U) := by
  have h₁ : (week (k+1) N M + 1)*U ≤ travelBound k N M U := by
    unfold travelBound travel
    exact le_trans (Nat.mul_le_mul_left _ (show U ≤ (k+1)*U + (U+(k+1)*U) by omega))
      (Nat.le_add_right _ _)
  refine ⟨film_map B π,he,film_pair B π c,?_,?_,fun i => B.stop_initial h i,?_⟩
  · intro x
    have hp := B.actual_pace h hc ha c hu x
    rw [stamp_count α] at hp
    exact hp
  · intro z
    obtain ⟨l,hl,he'⟩ := ht c z
    have hh := B.orbit_speed h hc ha c hu α (V c z) l
    change separation (B.address (V c z)) (B.stops h π
      (((B.engine ha α).run c ^ l) (Lane.initial k N M (V c z)))) ≤ l*U at hh
    rw [he'] at hh
    exact hh.trans ((Nat.mul_le_mul_right U (by omega)).trans h₁)
  intro w z
  exact (B.station_speed h hc ha w hu α z).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans h₁)

end Book
end Mott
