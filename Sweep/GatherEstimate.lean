module

public import Sweep.GatherAll

/-! # A conditional fourth moment for the sum of individual winding squares -/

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




theorem simple_charge (s : α → Site L) (q₃ : Axis → α → ℝ) (j : Axis)
    (R : ℝ) (hδ : 0 ≤ δ) :
    δ^2 * simpleFourth D S (q₃ j) ≤ billPower D S (quartModes s q₃ R j hδ) := by
  rw [simpleFourth,billPower,← Weighted.eval_mul]
  refine Weighted.eval_mono _ fun a _ => ?_
  rw [← mul_pow]
  have ha : 0 ≤ arcPower (D.run a.1) (marks a.2) (q₃ j) := sum_nonneg fun _ _ => sq_nonneg _
  refine pow_le_pow_left₀ (mul_nonneg hδ ha) ?_ _
  rw [arc_score,shard_sum,mul_sum]
  exact sum_le_sum fun _ _ => quart_single s q₃ R j hδ _

def gatherBill (α : Type) [Fintype α] (L Q J m t n k : ℕ) (R δ f X η κ Λ : ℝ) :=
  gatherFactor (Fintype.card α) n η * (fourthBound α L Q J m t n k R δ f X η κ Λ / δ^2)

theorem gather_estimate (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : QuartSize L Q J N m t R δ) (j : Axis) (hδ : 0 < δ)
    (hη : 0 < η) (hu : 16*η ≤ 1/2) (hn : 1 ≤ n) (hN : 1 ≤ (2:ℝ)^n*η)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (h₀ : 0 ≤ ρ)
    (hk : 0 < κ) (hκ : ρ + drainCost Q R δ ≤ κ) (ht : 380*κ*n*markLoss n k ≤ 1) :
    (fair ι).law.eval (fun c => self (q₃ j) (D.run c) ^ 2) ≤
      gatherBill α L Q J m t n k R δ (flow (q₃ j) univ) (chargeMass s q₃ univ) η κ
        (openingRisk D η s Q m F) := by
  let A := fourthBound α L Q J m t n k R δ (flow (q₃ j) univ) (chargeMass s q₃ univ) η κ
    (openingRisk D η s Q m F)
  have he (S : Spray α) (r : ℝ) (hr : η ≤ r) (hr' : r ≤ 1/2)
      (hs : ∀ z, S.p z = r) : simpleFourth D S (q₃ j) ≤ A/δ^2 := by
    have he : S = uniformPins α (hη.trans_le hr) hr' := by
      obtain ⟨p,hp⟩ := S
      have hp' : p = fun _ => r := funext hs
      subst p
      rfl
    rw [he,le_div_iff₀ (by positivity),mul_comm]
    refine (simple_charge D _ s q₃ j R ha.nonneg).trans ?_
    refine le_trans ?_ (fourth_all D hb hf hq ha j hη hr hr' hn hN hρ h₀ hk hκ ht)
    exact (le_add_of_nonneg_left (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _)).trans
      (le_add_of_nonneg_right (billDiag_nn D _ _))
  have hA : 0 ≤ A/δ^2 :=
    (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _).trans
      (he (uniformPins α hη (by linarith)) _ le_rfl (by linarith) (fun _ => rfl))
  exact gather_power D hA hη hu hN he

end Mott.Wind.Resolvent
