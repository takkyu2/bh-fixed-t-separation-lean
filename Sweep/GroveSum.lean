module

public import Sweep.GroveEdge

/-! # Summable overlap for charts of unequal radius -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch
variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {x y : X}
  {L j u t : ℕ} [NeZero L] {s : X → Site L} {o v : Site L}
  {r : Site L → ℕ} {f : X → ℝ} {F : Site L → ℝ}


def pathPrice : ℝ := 686 * ∑' i : ℕ, 1/(i:ℝ)^2

theorem pathPrice_pos : 0 ≤ pathPrice :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

theorem localD_level (hk : Markov K) (s : X → Site L) (f : X → ℝ) (hu : 1 ≤ u)
    (hw : width (u+1) ≤ L) :
    ∑ o, localD K s f o u ≤ 1/(u:ℝ)^2 * (686 * Sweep.Chain.energy K f) := by
  have hh (x : X) :
      #{o : Site L | x ∈ vicinityAt s o (u+1)} ≤ width (u+1)^3 := by
    refine (card_le_card ?_).trans (packed_sites hw (s x))
    intro o ho
    exact Tags.mem_ball.mpr ((sep_symm _ _).trans_le (mem_vicinityAt.mp (mem_filter.mp ho).2))
  have hp : 0 < (u:ℝ) := Nat.cast_pos.mpr hu
  simp only [localD,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  refine (Sweep.Chain.overlap (fun o => vicinityAt s o (u+1)) hh _ (hk.fee_pos f)).trans ?_
  rw [sum_fee,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (width_cubic hu)
    (mul_nonneg (by norm_num) (hk.energy_pos f))).trans_eq ?_
  field_simp
  ring

theorem routes.budget (h : routes K s r) (hk : Markov K) (f : X → ℝ) :
    ∑ o, localD K s f o (r o) ≤ pathPrice * Sweep.Chain.energy K f := by
  let I := univ.image r
  refine le_trans (b:=∑ o, ∑ i ∈ I, localD K s f o i) (sum_le_sum fun o _ =>
    single_le_sum (fun i _ => localD_pos hk s f o i) (mem_image_of_mem r (mem_univ o))) ?_
  rw [sum_comm]
  have hh : ∑ i ∈ I, 1/(i:ℝ)^2 ≤ ∑' i : ℕ, 1/(i:ℝ)^2 :=
    Summable.sum_le_tsum I (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have he (i : ℕ) (hi : i ∈ I) :
      ∑ o, localD K s f o i ≤ 1/(i:ℝ)^2 * (686 * Sweep.Chain.energy K f) := by
    obtain ⟨o,_,rfl⟩ := mem_image.mp hi
    exact localD_level hk s f (h o).1 (h o).2.1
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,pathPrice,mul_comm (686:ℝ) (∑' i : ℕ, 1/(i:ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (mul_nonneg (by norm_num) (hk.energy_pos f))

end Mott.Spatial
