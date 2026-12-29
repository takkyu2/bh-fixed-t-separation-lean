module

public import Sweep.ShardGain

/-! # Reassemble the mixed charges without counting any marked segment twice -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


namespace TestSet
variable (G : TestSet α) {J : ℝ}


theorem fragment_collect (f : Perm α) (P U : Finset α) (w : α → ℝ) :
    ∑ B ∈ fragments f P, ∑ x ∈ B ∩ U, w x = ∑ x ∈ U, w x := by
  have he (B : Finset α) : B ∩ U = U.filter (· ∈ B) := by ext; simp [and_comm]
  simp only [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨B,hb,hx⟩ := fragment_at f P x
  rw [sum_eq_single_of_mem B hb,ite_eq_left hx]
  exact fun C hc hne => ite_eq_right (fun hy => hne (fragment_unique hc hb hy hx))

theorem combine (hJ : 1 ≤ J) (hP : P ⊆ U)
    (hk : ∀ B ∈ fragments f P, #(B ∩ U) ≤ k) :
    G.diagonal f P ≤ (1+1/J)*G.diagonal f U + markLoss J k*G.crossTotal f U := by
  let w (x : α) := (1+1/J)*G.score f U x^2 + markLoss J k * G.mixed f U x
  have h₀ : 0 < J := by linarith
  have ha : G.diagonal f P ≤ ∑ B ∈ fragments f P,
      ((∑ x ∈ B ∩ U, w x) + (1+1/J)*(if Disjoint B U then G.mass B ^ 2 else 0)) := by
    refine sum_le_sum fun B hb => ?_
    split
    · rename_i hd
      rw [disjoint_iff_inter_eq_empty.mp hd,sum_empty,zero_add,add_mul,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    rw [mul_zero,add_zero]
    exact G.part_join hJ hb hP (by assumption) (hk B hb)
  rw [sum_add_distrib,fragment_collect,← mul_sum,← sum_filter] at ha
  have hb : ∑ B ∈ (fragments f P).filter (fun B => Disjoint B U), G.mass B ^ 2 ≤
      G.darkFourth f U := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    exact fun B hb => fragment_untouched (mem_filter.mp hb).1 hP (mem_filter.mp hb).2
  refine ha.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq ?_)
  unfold w crossTotal
  rw [sum_add_distrib,← mul_sum,← mul_sum,diagonal_eq,mul_add (1+1/J),add_right_comm]

end TestSet

end Mott.Wind.Resolvent
