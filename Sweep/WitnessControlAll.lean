module

public import Sweep.WitnessField

/-! # Return probability times the bill for probing arcs at all scales -/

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




def missedPower (q : α → ℝ) :=
  (blend ι S).eval (fun a => removedPower (D.run a.1) (marks a.2) q)

def missPrice (α : Type) [Fintype α] (L Q N t n k F : ℕ) (η ρ A Λ : ℝ) :=
  (F*ρ+1) * scorePrice α n k (returnFee L Q N t η * A) +
    (2*48019^2*(Fintype.card α:ℝ)^5) * Λ

omit [NeZero L] in
theorem missed_field (hr : ∀ y, S.p y = η) (hp : 0 < η) (hu : η ≤ 1/2)
    (ho : 0 < ρ) (hw : ρ ≤ 1/2) (hq : ∀ x, |q x| ≤ 1)
    (s : α → Site L) (Q m F : ℕ) :
    missedPower D S q ≤ (F*ρ+1) * scorePieces (uniformPins α ho hw) (blend ι S) (fun a => D.run a.1)
        (fun a => darkField D η s Q m F a q) +
      (2*48019^2*(Fintype.card α:ℝ)^5) * openingRisk D η s Q m F := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (unsafe_rate D S hr hp hu s Q m F) (by positivity)))
  rw [Weighted.event_flag,scorePieces,← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun a _ => ?_
  by_cases ha : unsafeSample D η s Q m F a
  · rw [flag_one ha,mul_one]
    exact (removed_rough _ _ hq).trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
      (Weighted.eval_nonneg _ fun _ _ => pieces_pos _ _ _)))
  rw [flag_zero ha,mul_zero,add_zero,field_removed D a ha]
  exact pieces_mean (uniformPins α ho hw) (fun _ => rfl) ho (field_length D η s Q m F a q)

theorem missed_control (hb : D.Built) (hf : Embedded D s q₃)
    (hm : m ≤ t^2) (ht : 1 ≤ t) (hn : window Q L ≤ 2^N)
    (hl : 16*t^2+3 ≤ L) (hp : 0 < η) (hu : η ≤ 1/2)
    (ho : 0 < ρ) (hw : ρ ≤ 1/2) (hJ : 1 ≤ n) (hN : 1 ≤ (2:ℝ)^n*ρ) (j : Axis) (k F : ℕ) {A : ℝ}
    (ha : Fintype.card α ≤ A)
    (h : ∀ r, ρ ≤ r → ∀ (hr : 0 < r) (ht : r ≤ 1/2),
      (blend ι (uniformPins α hr ht)).eval (fun a => arcPower (D.run a.1) (marks a.2) (q₃ j)) ≤ A) :
    missedPower D (uniformPins α hp hu) (q₃ j) ≤
      missPrice α L Q N t n k F η ρ A (openingRisk D η s Q m F) := by
  let T := uniformPins α hp hu
  have hq : ∀ x, |q₃ j x| ≤ 1 := fun x => (hf.2 j (fun _ => false) x).1
  have hW : (blend ι T).total = 1 := Weighted.paired_total _ (Coins.total _) (total T)
  have hm' := returnFee_nonneg L Q N t hp.le
  have hA := (Nat.cast_nonneg _).trans ha
  refine (missed_field D T (fun _ => rfl) hp hu ho hw hq s Q m F).trans (add_le_add
    (mul_le_mul_of_nonneg_left (score_control _ _ _ hW
      (fun a => field_wide D hf hl a j η Q m F)
      (field_cap D hq η s Q m F) hJ ho hw hN (mul_nonneg hm' hA) k ?_ ?_)
        (by positivity)) le_rfl)
  · refine (far_price D hb hf hm ht hn hp hu univ (q₃ j) F).trans
      (mul_le_mul_of_nonneg_left ?_ hm')
    refine ((fair ι).law.eval_upper (Coins.total _) ?_).trans ha
    intro c _
    rw [arc_full]
    have ht (x : α) : q₃ j x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hq x)
    simpa using sum_le_sum (s := univ) fun x _ => ht x
  intro r hr hr' ht'
  let H := uniformPins α hr' ht'
  have hv := h r hr hr' ht'
  rw [blend_reverse] at hv
  unfold scoreFar
  rw [Weighted.eval_swap _ H.law (fun a y =>
    farPower (D.run a.1) (marks y) s t (darkField D η s Q m F a (q₃ j)))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hm')
  rw [← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun y _ => far_price D hb hf hm ht hn hp hu (marks y) (q₃ j) F

end Mott.Wind.Resolvent
