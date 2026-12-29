module

public import Sweep.GatherGrid

/-! # A fourth moment bound for the sum of squared loop rewards -/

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


open Spray

variable (S : Spray α)

variable {r η : ℝ} {n k : ℕ}


def gatherFactor (T n : ℕ) (η : ℝ) := 8*(T * (16*η) + 1)^2 + 2048*((n:ℝ)+1)^2

def simpleFourth (q : α → ℝ) :=
  (blend ι S).eval (fun a => arcPower (D.run a.1) (marks a.2) q ^ 2)

theorem mean_bill (q : α → ℝ) :
    (fair ι).law.eval (fun c => meanPacket S (D.run c) q ^ 2) ≤ simpleFourth D S q := by
  rw [simpleFourth,blend,Weighted.paired_eval]
  exact Weighted.eval_mono _ fun c _ => mean_square S (D.run c) q

theorem square_grid (hr : ∀ z, S.p z = 16*η) (hp : 0 < η) (hu : 16*η ≤ 1/2)
    (hn : 1 ≤ (2:ℝ)^n*η) (f : Perm α) (q : α → ℝ) :
    self q f ^ 2 ≤ 8*overhead S^2 * meanPacket S f q ^ 2 +
      2048 * (#(sprayGrid η n):ℝ) * ∑ j ∈ sprayGrid η n, meanPacket (scale univ j) f q ^ 2 := by
  let g := fun j => meanPacket (scale univ j) f q
  have hi : 0 ≤ self q f := sum_nonneg fun _ _ => cost_nonneg _ _
  have hh : (∑ j ∈ sprayGrid η n, g j)^2 ≤
      (#(sprayGrid η n):ℝ) * ∑ j ∈ sprayGrid η n, g j ^ 2 := sq_sum_le_card_mul_sum_sq
  apply (pow_le_pow_left₀ hi (gather_grid S hr hp hu hn f q) 2).trans
  have ht := sq_nonneg (2*overhead S*meanPacket S f q-32*∑ j ∈ sprayGrid η n, g j)
  unfold g at ht hh
  linarith only [ht,hh]

theorem gather_power {A : ℝ} (hA : 0 ≤ A) (hp : 0 < η) (hu : 16*η ≤ 1/2)
    (hn : 1 ≤ (2:ℝ)^n*η)
    (hh : ∀ S : Spray α, ∀ r, η ≤ r → r ≤ 1/2 → (∀ z, S.p z = r) → simpleFourth D S q ≤ A) :
    (fair ι).law.eval (fun c => self q (D.run c) ^ 2) ≤
      gatherFactor (Fintype.card α) n η * A := by
  let S := uniformPins α (by positivity : 0 < 16*η) hu
  have h₁ := (mean_bill D S q).trans (hh S (16*η) (by linarith) hu (fun _ => rfl))
  have h₂ (j) (hj : j ∈ sprayGrid η n) :
      (fair ι).law.eval (fun c => meanPacket (scale univ j) (D.run c) q ^ 2) ≤ A := by
    apply (mean_bill D _ q).trans
    refine hh _ _ (mem_filter.mp hj).2 ?_ (fun z => by simp [scale])
    have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
    rw [div_le_iff₀ (by positivity)]; linarith
  apply ((fair ι).law.eval_mono fun c _ =>
    square_grid S (fun _ => rfl) hp hu hn (D.run c) q).trans
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,
    Weighted.eval_sum _ _ (fun j c => meanPacket (scale univ j) (D.run c) q ^ 2)]
  have he := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul] at he
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))).trans
  have hs : overhead S = (Fintype.card α:ℝ) * (16*η) + 1 := by simp [S,overhead,uniformPins]
  rw [hs,gatherFactor,add_mul]
  apply add_le_add le_rfl
  rw [← mul_assoc, mul_assoc (2048:ℝ) _ _]
  rw [← sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (grid_count η n) _) (by norm_num)) hA

end Mott.Wind.Resolvent
