module

public import Sweep.PinSpray

/-! # Dyadic placement of pins on a fixed transversal -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


def scale (T : Finset α) (j : ℕ) : Spray α where
  p x := if x ∈ T then 1/(2*2^j) else 0
  bounds x := by
    split
    · have h := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    norm_num

omit [Fintype α] in
theorem volume (T C : Finset α) (j : ℕ) :
    ∑ x ∈ C, (scale T j).p x = ((C ∩ T).card:ℝ) / (2*2^j) := by
  simp only [scale,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one_div]

theorem dyad {m J : ℕ} (hm : 0 < m) (hJ : m ≤ 2^J) :
    ∃ j ∈ range (J+1), 2^j ≤ 2*m ∧ m ≤ 2^j := by
  induction J with
  | zero => exact ⟨0,by simp,by simp; omega,hJ⟩
  | succ J ih =>
    by_cases h : m ≤ 2^J
    · obtain ⟨j,hj,hk⟩ := ih h
      exact ⟨j,mem_range.mpr ((mem_range.mp hj).trans (by omega)),hk⟩
    exact ⟨J+1,mem_range.mpr (by omega),by rw [pow_succ]; omega,hJ⟩

theorem active_rate (T : Finset α) {j : ℕ} (hC : C ∈ loops f)
    (hl : 2^j ≤ 2*(C ∩ T).card) (hh : (C ∩ T).card ≤ 2^j) :
    1/8 ≤ alone (scale T j) f C := by
  have hl' : (2:ℝ)^j ≤ 2*((C ∩ T).card:ℝ) := by exact_mod_cast hl
  have hh' : ((C ∩ T).card:ℝ) ≤ 2^j := by exact_mod_cast hh
  apply single_weight _ hC
  · rw [volume,le_div_iff₀ (by positivity)]; linarith
  rw [volume,div_le_iff₀ (by positivity)]; linarith

def transversal (f : Perm α) (T : Finset α) := ∀ C ∈ loops f, (C ∩ T).Nonempty

theorem scale_sum (T : Finset α) {J : ℕ} (ht : transversal f T)
    (hJ : T.card ≤ 2^J) (q : α → ℝ) :
    self q f ≤ 8 * ∑ j ∈ range (J+1), soloSum (scale T j) f q := by
  unfold self soloSum
  rw [sum_comm (s := range _),mul_sum]
  refine sum_le_sum fun C hc => ?_
  obtain ⟨j,hj,hl,hh⟩ := dyad (card_pos.mpr (ht C hc)) ((card_le_card inter_subset_right).trans hJ)
  have hr := active_rate T hc hl hh
  rw [← mul_sum,mul_left_comm]
  have he : 1 ≤ 8 * ∑ i ∈ range (J+1), alone (scale T i) f C := by
    have ha := single_le_sum (s := range (J+1)) (f := fun i => alone (scale T i) f C)
      (fun i _ => alone_nonneg _ _ _) hj
    linarith
  exact le_mul_of_one_le_right (cost_nonneg _ _) he

end Mott.Wind.Resolvent
