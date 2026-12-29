module

public import Sweep.CrossFinish

/-! # An explicit fourth moment estimate for the deletion of unmarked loops -/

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


def fourthBound (α : Type) [Fintype α] (L Q J m t n k : ℕ) (R δ f X η κ Λ : ℝ) :=
  let A := fourthBase α L Q J m t R δ f X η Λ
  fourthPrice α n k A (fourthCross α L Q m R κ A Λ)

theorem fourth_bound (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : QuartSize L Q J N m t R δ) (j : Axis)
    (hη : 0 < η) (hu : η ≤ 1/2) (hn : 1 ≤ n) (hN : 1 ≤ (2:ℝ)^n*η)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (h₀ : 0 ≤ ρ)
    (hk : 0 < κ) (hκ : ρ + drainCost Q R δ ≤ κ) (ht : 380*κ*n*markLoss n k ≤ 1) :
    let S := uniformPins α hη hu
    let G := quartModes s q₃ R j ha.nonneg
    retainedFourth D S G + billPower D S G + billDiag D S G ≤
      fourthBound α L Q J m t n k R δ (flow (q₃ j) univ) (chargeMass s q₃ univ) η κ
        (openingRisk D η s Q m F) := by
  intro S G
  let Λ := openingRisk D η s Q m F
  let A := fourthBase α L Q J m t R δ (flow (q₃ j) univ) (chargeMass s q₃ univ) η Λ
  let W := fourthCross α L Q m R κ A Λ
  have hl : 0 ≤ Λ := openingRisk_nn D η s Q m F
  have ha' : 0 ≤ A := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hl)
  have hw : 0 ≤ W := fourthCross_nn ha' hl hk L Q m R
  have hg : G.cap := cap_modes s (fun i z => (hf.2 i (fun _ => false) z).1) R j ha.nonneg ha.cap
  refine combined_bound D G hg hη hu hn hN (A := A) hw hk ht ?_ ?_
  · have hh := quart_result D S (covers_all _ _ _) hb (fun _ => rfl) hη hu hf hq ha j
    have he := (risk_cost D S (fun _ => rfl) hη le_rfl hu s Q m F).1
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (by norm_num)) le_rfl)
  intro r hr hp hw' T
  have hh := mixed_control D T (covers_all _ _ _) hb (fun _ => rfl) hp hw' hf hq ha j hρ h₀ hk hκ
    (charge_scale hk hn ht).1
  obtain ⟨he,ho⟩ := risk_cost D T (fun _ => rfl) hη hr hw' s Q m F
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))) ho) zero_le_two) le_rfl)

end Mott.Wind.Resolvent
