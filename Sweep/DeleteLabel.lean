module

public import Sweep.Distinguished

/-! # One-particle deletion and a lower bound for returning it to its starting site -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {X : Type} [Fintype X] [DecidableEq X] {w : X → ℝ} {b c : ℝ}

def part (i : X) (w : X → ℝ) : Remaining i → ℝ := fun k => w k.val

def leftBehind (L : ℕ) (i : X) (b : ℝ) (w : X → ℝ) (a : Site L) :=
  cloud L b (part i w) - diagonal (fun x => b * population x a)

theorem cloud_split (i : X) (b : ℝ) (w : X → ℝ) :
    cloud L b w =
      axisBlock (join i L) (leftBehind L i b w) +
      axisBlock (other (join i L)) (fun _ => Mott.cubicRates L (w i)) := by
  ext u v
  obtain ⟨⟨x,a⟩,rfl⟩ := (join i L).surjective u
  obtain ⟨⟨y,d⟩,rfl⟩ := (join i L).surjective v
  rw [Matrix.add_apply,axisBlock_entry,axisBlock_other]
  change cloud L b w (append i x a) (append i y d) = _
  have he : append i x a = append i y d ↔ x = y ∧ a = d := by simp [append]
  simp only [cloud,of_apply,he,leftBehind,Matrix.sub_apply,diagonal_apply]
  rw [split_sum i]
  simp only [part,hit_self,hit_other,interactions_more]
  by_cases hx : x=y <;> by_cases hy : a=d <;> simp only [hx,hy,↓reduceIte,and_self,false_and,and_false, sum_const_zero] <;> ring

theorem delete_bound (i : X) (hb : 0 ≤ b) (hw : ∀ k, 0 ≤ w k)
    (x y : Others i L) (a d : Site L) :
    exp (cloud L b w) (append i x a) (append i y d) ≤
      exp (cloud L b (part i w)) x y * singleHeat L (w i) a d := by
  rw [singleHeat,← factorized (join i L)]
  refine heat_mono (cloud_off b hw) ?_ _ _
  intro u v
  rw [cloud_split i b w,Matrix.add_apply,Matrix.add_apply]
  apply add_le_add_left
  obtain ⟨⟨r,h⟩,rfl⟩ := (join i L).surjective u
  obtain ⟨⟨t,k⟩,rfl⟩ := (join i L).surjective v
  rw [axisBlock_entry,axisBlock_entry]
  split
  · rw [leftBehind,Matrix.sub_apply]
    apply sub_le_self
    rw [diagonal_apply]
    split
    · exact mul_nonneg hb (population_pos _ _)
    exact le_rfl
  exact le_rfl

theorem return_bound (i : X) (hb : 0 ≤ b) (hw : ∀ k, 0 ≤ w k)
    (hs : Fintype.card (Remaining i) ≤ L^3) (x y : Others i L) :
    ((L^3:ℕ):ℝ) * exp (cloud L b (part i w)) x y ≤
      Real.exp (2*b) * ∑ a, exp (cloud L b w) (append i x a) (append i y a) := by
  have hi (x : Others i L) : ∑ a, b * population x a ≤ Fintype.card (Site L) * b := by
    rw [← mul_sum,population_sum,Mott.site_card,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hb
  have hn (x : Others i L) (a : Site L) : 0 ≤ b * population x a :=
    mul_nonneg hb (population_pos _ _)
  have h := penalty (D := fun a (x : Others i L) => b * population x a)
    (R := max b (Fintype.card (Site L)*b))
    (cloud_off (L := L) (w := part i w) b fun j => hw j.val) (fun a x => hn x a) hi (fun a z =>
      (single_le_sum (fun y _ => hn z y) (mem_univ a)).trans ((hi z).trans (le_max_right _ _)))
    (le_max_left _ _) x y
  simp only [Mott.site_card] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (Real.exp_pos _).le)
  change exp (leftBehind L i b w a) x y ≤ _
  have ho : PositiveOff (axisBlock (join i L) (leftBehind L i b w)) := by
    intro u v he
    obtain ⟨⟨r,s⟩,rfl⟩ := (join i L).surjective u
    obtain ⟨⟨t,k⟩,rfl⟩ := (join i L).surjective v
    rw [axisBlock_entry]
    split
    next e =>
      subst k
      have hn : r ≠ t := fun h => he (by rw [h])
      rw [leftBehind,Matrix.sub_apply,diagonal_apply_ne _ hn,sub_zero]
      exact cloud_off (L := L) (w := part i w) b (fun j => hw j.val) r t hn
    exact le_rfl
  let H := axisBlock (other (join i L)) (fun _ => Mott.cubicRates L (w i))
  have hp (r s) : 0 ≤ H r s := by
    simp only [H,axisBlock,of_apply]
    split
    · exact Mott.traffic_nonneg (fun _ => hw i) _ _
    exact le_rfl
  rw [cloud_split i b w]
  refine le_trans ?_ (heat_mono (B := axisBlock (join i L) (leftBehind L i b w) + H)
    ho (fun r s => le_add_of_nonneg_right (hp r s)) (append i x a) (append i y a))
  simp [append,axisBlock_heat]

end Kernel
end Sweep
