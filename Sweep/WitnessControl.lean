module

public import Sweep.WitnessScores

/-! # Only logarithmically many dyadic losses in the charge of a dark winding cycle -/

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



variable {Ω : Type} (W : Weighted Ω) (e : Ω → Perm α) (v : Ω → α → ℝ)


def scorePrice (α : Type) [Fintype α] (n k : ℕ) (A : ℝ) :=
  9 * (2*markLoss n k*A + thinError α k + n*(markLoss n k*A + thinError α k))

omit [NeZero L] in
theorem score_control (hW : W.total = 1) (hw : ∀ a, wide (e a) s t (v a))
    (hq : ∀ a x, |v a x| ≤ 1) (hJ : 1 ≤ J) (hη : 0 < η) (hu : η ≤ 1/2)
    (hN : 1 ≤ (2:ℝ)^J*η) {A : ℝ} (ha : 0 ≤ A) (k : ℕ)
    (hh : scoreFull W e v s t ≤ A)
    (h : ∀ r, η ≤ r → ∀ (hp : 0 < r) (ht : r ≤ 1/2),
      scoreFar (uniformPins α hp ht) W e v s t ≤ A) :
    scorePieces (uniformPins α hη hu) W e v ≤ scorePrice α J k A := by
  let u := fun r : ℝ => if h : 0 < r ∧ r ≤ 1/2 then
    scorePieces (uniformPins α h.1 h.2) W e v else 0
  have he (r : ℝ) (hp : 0 < r) (hr : r ≤ 1/2) :
      u r = scorePieces (uniformPins α hp hr) W e v :=
    by simp only [u,dite_eq_left (show 0 < r ∧ r ≤ 1/2 from ⟨hp,hr⟩)]
  have h₀ := thinError_pos (α := α) k
  have ht := markLoss_ge (show (1:ℝ) ≤ J by exact_mod_cast hJ) k
  rw [← he]
  unfold scorePrice
  refine dyadic_loss hJ hη hu hN (by positivity) (by positivity) ?_ ?_
  · intro r hr hs hp
    rw [he r (hη.trans_le hr) hs]
    exact (score_top _ W e v hW hw hq (fun _ => rfl) hp hs hJ k).trans
      (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl)
  intro r hr hs
  have hp := hη.trans_le hr
  have h₂ : 2*r ≤ 1/2 := by linarith
  have hl : η ≤ 2*r := by linarith
  rw [he r hp (by linarith),he (2*r) (hη.trans_le hl) h₂]
  refine (score_twice _ W e v hW hw hq (fun _ => rfl) hp h₂ hJ k).trans ?_
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (score_nn _ _ _ _))
    (add_le_add (mul_le_mul_of_nonneg_left (h (2*r) hl (hη.trans_le hl) h₂) (by positivity)) le_rfl)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Mott.Wind.Resolvent
