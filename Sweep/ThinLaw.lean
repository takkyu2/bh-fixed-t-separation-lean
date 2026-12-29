module

public import Sweep.ThinCross
public import Sweep.SoftCross

/-! # Integrating the current balance without charging the total number of missed loops -/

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




def driftPair (q : α → ℝ) :=
  (blend ι S).eval fun a => flow q (kept D a) * (flow q univ - kernelTrace D S (kept D a) q)

theorem drift_balance (hs : Covers D S) (q : α → ℝ) :
    currentSquare D S q = missedPower D S q + driftPair D S q := by
  have h := all_first D S hs (flow q) (fun _ => q)
  change _ = (blend ι S).eval (fun a => ∑ C ∈ dark (D.run a.1) (marks a.2),
    flow q (kept D a ∪ C) * flow q C) at h
  simp only [driftPair,currentSquare,missedPower,kept,dark_cross,mul_sub,← sq,Weighted.eval_sub,
    Weighted.eval_add] at h ⊢
  linarith only [h]

omit [NeZero L] in
theorem drift_bad (hp : 0 < r) (s : α → Site L) (Q m : ℕ) :
    (#(univ : Finset α) * (1/r+1):ℝ)^2 * exceptionRate D S (r/4096) s Q m ≤
      quartError D S r s Q m := by
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2)
    (Weighted.event_nonneg _ _)
  have h₁ : 0 ≤ (#(univ : Finset α):ℝ)*(1/r+1) := by positivity
  unfold worst
  linarith only [h₁,Nat.cast_nonneg (α := ℝ) #(univ : Finset α),
    sq_nonneg ((#(univ : Finset α):ℝ)*(1/r+1))]

theorem drift_mean (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (j : Axis) :
    currentSquare D S (q₃ j) ≤
      2 * missedPower D S (q₃ j) + 2 * flow (q₃ j) univ^2 +
      2 * traceLoss L Q J N m R (retainedFourth D S (quartModes s q₃ R j ha.nonneg)) +
      2 * quartError D S r s Q m := by
  let T := fun a => traceLoss L Q J N m R
    ((quartModes s q₃ R j ha.nonneg).mass (kept D a) ^ 2)
  have hh := (blend ι S).eval_mono fun a _ =>
    sample_drift D S hs hb (P := marks a.2) (c := a.1) rfl hr hp hu hf hq ha j
  have ht : (blend ι S).eval T =
      traceLoss L Q J N m R (retainedFourth D S (quartModes s q₃ R j ha.nonneg)) := by
    simp only [T,traceLoss,retainedFourth,div_eq_mul_inv,Weighted.eval_right,
      Weighted.eval_mul,Weighted.eval_add,blend_const]
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,blend_const,
    Weighted.eval_mul,← Weighted.event_flag] at hh
  have hi : (blend ι S).eval (fun a => (flow (q₃ j) (kept D a))^2/2) =
      currentSquare D S (q₃ j)/2 := by
    simp only [currentSquare,div_eq_mul_inv,Weighted.eval_right]
  change driftPair D S (q₃ j) ≤ _ + _ + (blend ι S).eval T +
    _ * exceptionRate D S (r/4096) s Q m at hh
  rw [ht] at hh
  simp only [kept] at hh hi
  linarith only [hh,hi,drift_balance D S hs (q₃ j),drift_bad D S hp s Q m]

end Mott.Wind.Resolvent
