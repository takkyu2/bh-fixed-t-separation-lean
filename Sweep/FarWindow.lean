module

public import Sweep.FarShort

/-! # Error of replacing all marks seen from a spatial window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet


def matchWindow (s : α → Site L) (u : Site L) (k : ℕ) (B C : Finset α) :=
  ∀ x, separation u (s x) ≤ k → (x ∈ B ↔ x ∈ C)

theorem window_paid (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N) (hl : Patch.width (t^2) ≤ L)
    (hp : 0 < r) (hu : r ≤ 1/2) (hk : Patch.width k ≤ L) (u : Site L) (F : ℕ) :
    (blend ι (uniformPins α hp hu)).event (fun a =>
      ¬matchWindow s u k (kept D a) (lasting (D.run a.1) (room Q (t^2)))) ≤
    room Q k * cutRisk D r s Q m F N t := by
  let W := blend ι (uniformPins α hp hu)
  let A := univ.filter fun x => separation u (s x) ≤ k
  let H := fun x (a : Toss ι × Toss α) =>
    ¬ (x ∈ kept D a ↔ x ∈ lasting (D.run a.1) (room Q (t^2)))
  have hc : #A ≤ room Q k := crowded_near hq hk u fun _ h => (mem_filter.mp h).2
  have hh : 0 ≤ cutRisk D r s Q m F N t := add_nonneg (by positivity)
    (add_nonneg (returnFee_nonneg _ _ _ _ hp.le) (openingRisk_nn _ _ _ _ _ _))
  refine (W.event_union A H ?_).trans ((sum_le_card_nsmul A (fun x => W.event (H x))
    (cutRisk D r s Q m F N t) (fun x _ => cutoff_paid D hb hf hq hm ht hn hl hp hu x F)).trans ?_)
  · intro a _ ha
    unfold matchWindow at ha
    push Not at ha
    obtain ⟨x,hx,he⟩ := ha
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,by unfold H; tauto⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hh

end Mott.Wind.Resolvent
