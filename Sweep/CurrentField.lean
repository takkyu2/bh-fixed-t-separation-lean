module

public import Sweep.CurrentBoost

/-! # Label-independent edge fields and their canonical trace test -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def draw (z : Edge L → ℝ) (e : Event L) := e.elim 0 fun p => z p.1

def price (v : ℝ) (z : Edge L → ℝ) (x : Config L) :=
  ∑ e, v * fee (z e) * population x (src e)

theorem row_price (v g : ℝ) {z : Edge L → ℝ} (h : Oriented (draw z)) :
    rows (selfAdj (tilted v g (draw z)) - walk L v g) = price v z := by
  rw [increment v g h]
  funext x
  have hh := marked_action v g (fee ∘ draw z) x (fun _ => 1)
  simp only [mul_one] at hh
  rw [rows,hh,Fintype.sum_option]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  simp only [draw,Function.comp_apply,Option.elim_none,Option.elim_some,fee_zero,mul_zero,
    zero_add,price,population,mul_sum,rate]
  refine sum_congr rfl fun e _ => sum_congr rfl fun j _ => ?_
  split <;> ring

theorem price_comm (v : ℝ) (z : Edge L → ℝ) :
    Commute (joiner H₀) (diagonal (price v z)) := by
  apply commutes
  intro σ x y
  have hp (a : Site L) : population (rename σ x) a = population x a :=
    Equiv.sum_comp σ (fun j => if x j = a then (1:ℝ) else 0)
  simp only [diagonal_apply,(rename σ).injective.eq_iff,price,hp]

theorem tilted_comm (v g : ℝ) (z : Edge L → ℝ) :
    Commute (joiner H₀) (tilted v g (draw z)) := by
  apply commutes
  intro σ x y
  have he (j) (a : Site L) :
      Function.update (rename σ x) j a = rename σ (Function.update x (σ j) a) := by
    funext k
    change Function.update (x ∘ σ) j a k = Function.update x (σ j) a (σ k)
    by_cases hk : k = j
    · simp [hk]
    simp [hk,σ.injective.ne hk]
  have hr : rate v g (rename σ x) none = rate v g x none := by
    have ho : pairs (rename σ x) = pairs x := by
      change Mott.potential (Mott.occupation (x ∘ σ)) = Mott.potential (Mott.occupation x)
      rw [Mott.occupation_comp]
    simp [rate,ho]
  simp only [tilted,insertWeight,of_apply,Fintype.sum_option,hr]
  conv_lhs => rhs; rw [Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Fintype.sum_prod_type]
  congr 1
  · exact if_congr (rename σ).injective.eq_iff rfl rfl
  refine sum_congr rfl fun e _ => ?_
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ => ?_
  simp only [advance,Option.elim_some,he,(rename σ).injective.eq_iff,rate,Function.comp_apply,draw]
  rfl

end Sweep.Current
