module

public import Sweep.WitnessWide
public import Sweep.MissedPlan

/-! # A one-point test for a missed cycle travelling outside the observation ball -/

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


theorem unlit_far (hb : D.Built) (hf : Embedded D s q₃)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N)
    (hp : 0 < η) (hu : η ≤ 1/2) (x : α) (F : ℕ) :
    (blend ι (uniformPins α hp hu)).event
      (fun a => reachableFar (D.run a.1) univ s t x ∧ darkRoot D η s Q m F a x) ≤
      returnFee L Q N t η := by
  have hh := sum_le_sum (s := univ) fun z _ =>
    ticket_bound D hb hf hm ht hn hp hu (mem_univ x) z (source x) F
  dsimp only at hh
  rw [← Weighted.eval_sum _ _ (fun z a =>
    ticket (D.run a.1) univ s t x z (source x) * flag (darkRoot D η s Q m F a x)),
    ← mul_sum,← Weighted.eval_sum _ _ (fun z c => ticket (D.run c) univ s t x z (source x))] at hh
  have he (f : Perm α) : flow (source x) (shard f univ x) = 1 := by
    simp [flow,source,shard_self f (mem_univ x)]
  simp only [← sum_mul,ticket_sum,he,one_pow,mul_one] at hh
  rw [Weighted.event_flag]
  refine le_trans ?_ (hh.trans (mul_le_of_le_one_right (returnFee_nonneg L Q N t hp.le)
    ((fair ι).law.eval_upper (Coins.total _) fun c _ => ?_)))
  · exact Weighted.eval_mono _ fun a _ => by
      unfold flag
      split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul,le_refl,zero_le_one] <;> tauto
  unfold flag
  split <;> norm_num

end Mott.Wind.Resolvent
