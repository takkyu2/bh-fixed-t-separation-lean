module

public import Sweep.CrossOne

/-! # Averaging both the restored mean and the centered energy -/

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


theorem toll_mean (hb : D.Built) (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hL : R ≤ L)
    (hκ : ρ + drainCost Q R δ ≤ κ) :
    let G := quartModes s q₃ R j hδ
    ((fair ι).law.eval fun c => G.mixed (D.run c) P x) ≤
    ((fair ι).law.eval fun c => G.score (D.run c) P x *
      (2*κ*fixedPrice D G P x c L Q m R + excessPrice D s Q m F P c)) := by
  intro G
  have he := (fair ι).law.eval_mono fun c _ => pair_toll D hf hl hs hQ hx c hρ hp j hδ hδ' R
  rw [Weighted.eval_add,Weighted.eval_mul] at he
  have hh := charges D G hb hx (centerAfter s Q m P x)
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left hh zero_le_two) le_rfl).trans ?_)
  rw [← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun c _ => ?_
  rw [mul_left_comm (2:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.score_pos _ _ _)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have hv := energy_price D hb hf hl hs hQ hx c j hδ hδ' hR hL
  have ht := mul_le_mul_of_nonneg_right hκ (fixedPrice_pos D G P x c L Q m R)
  dsimp only at hv
  linarith only [hv,ht]

def crossCost (G : TestSet α) (s : α → Site L) (Q m F : ℕ)
    (R κ : ℝ) (P : Finset α) (c : Toss ι) :=
  ∑ x ∈ P, G.score (D.run c) P x *
    (2*κ*fixedPrice D G P x c L Q m R + excessPrice D s Q m F P c)

theorem toll_all (hb : D.Built) (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (P : Finset α)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hL : R ≤ L)
    (hκ : ρ + drainCost Q R δ ≤ κ) :
    let G := quartModes s q₃ R j hδ
    ((fair ι).law.eval fun c => G.crossTotal (D.run c) P) ≤
    ((fair ι).law.eval (crossCost D G s Q m F R κ P)) := by
  intro G
  unfold TestSet.crossTotal crossCost
  rw [Weighted.eval_sum,Weighted.eval_sum]
  exact sum_le_sum fun _ hx => toll_mean D hb hf hl hs hQ hx hρ hp j hδ hδ' hR hL hκ

end Mott.Wind.Resolvent
