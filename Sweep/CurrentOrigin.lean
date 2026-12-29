module

public import Sweep.CurrentGram
public import Sweep.Homogeneous

/-! # Every label has uniform one-site marginal after the subgroup projection -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


open Mott.Marked
variable [NeZero L]

theorem slide_bulk (b v : ℝ) (a : Site L) (x y : Config L) :
    bulk L b v (slide a x) (slide a y) = bulk L b v x y := by
  have he : interactions (slide a x) = interactions x := by
    unfold interactions
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    have h (s : Site L) : population (slide a x) (s+a) = population x s := by
      change population (fun i => x i + a) (s+a) = _
      simp only [population,add_left_inj]
    simp only [Equiv.coe_addRight,h]
  have hi (i : Label L) : hit v i (slide a x) (slide a y) = hit v i x y := by
    change hit v i (fun j => x j + a) (fun j => y j + a) = _
    simp only [hit,shift_rate,add_left_inj]
    split_ifs <;> rfl
  simp only [bulk,cloud,of_apply,hi,he,(slide a).injective.eq_iff]

theorem slide_projected (v g : ℝ) (a : Site L) (x y : Config L) :
    projected H₀ v g (slide a x) (slide a y) = projected H₀ v g x y := by
  simp only [projected_eq,pooled]
  refine congrArg _ (sum_congr rfl fun s _ => ?_)
  exact exp_permute (slide a) (slide_bulk _ _ _) x (y ∘ s.val)

def localDiag (v g : ℝ) (j : Label L) (a : Site L) :=
  ∑ x : Config L, if x j = a then projected H₀ v g x x else 0

theorem local_move (v g : ℝ) (j : Label L) (a b : Site L) :
    localDiag H₀ v g j (a+b) = localDiag H₀ v g j a := by
  unfold localDiag
  rw [← Equiv.sum_comp (slide b)]
  refine sum_congr rfl fun x _ => ?_
  have hj : slide b x j = x j + b := rfl
  simp only [hj,add_left_inj,slide_projected]

theorem uniform (v g : ℝ) (j : Label L) (a : Site L) :
    localDiag H₀ v g j a = trace (projected H₀ v g) / ((L^3:ℕ):ℝ) := by
  have ht : trace (projected H₀ v g) = ∑ b, localDiag H₀ v g j b := by
    unfold localDiag
    rw [sum_comm]
    simp [trace]
  rw [ht,← Equiv.sum_comp (Equiv.addLeft a)]
  simp only [Equiv.coe_addLeft,local_move,sum_const,card_univ,Mott.site_card,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L)) : ((L^3:ℕ):ℝ) ≠ 0)]

end Sweep.Current
