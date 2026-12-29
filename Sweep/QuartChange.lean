module

public import Sweep.TestSet

/-! # The cost of restoring a circuit in the quadratic weight -/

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


variable (G : TestSet α) {m : ℕ} {r : ℝ}

def quartShift (m : ℕ) (w : Finset α → ℝ) (B C : Finset α) (q : α → ℝ) :=
  let d := flow (masked D m q (B ∪ C)) C
  2 * (w (B ∪ C) - w B) * (flow q B * d) - 10 * w (B ∪ C) * d^2

omit [Fintype ι] in
theorem affects (hc : mesh (D.run c) P = B) (hd : C ∈ dark (D.run c) P) (m : ℕ) :
    (∀ q, flow (masked D m q (B ∪ C)) C = flow q C) ∨
      (∀ q, flow (masked D m q (B ∪ C)) C = 0) := by
  subst B
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
  have he (z : α) (hz : z ∈ loop (D.run c) x) :
      z ∈ corePart D m (mesh (D.run c) P ∪ loop (D.run c) x) ↔
        x ∈ corePart D m (mesh (D.run c) P ∪ loop (D.run c) x) :=
    let hi := (core_isolated D (add_one (D.run c) P x) m).2.1
    ⟨fun h => follow h (mem_loop.mp hz).symm fun y => (hi y).mpr,
     fun h => follow h (mem_loop.mp hz) fun y => (hi y).mpr⟩
  by_cases hx : x ∈ corePart D m (mesh (D.run c) P ∪ loop (D.run c) x)
  · exact .inl fun _ => sum_congr rfl fun z hz => ite_eq_left ((he z hz).mpr hx)
  exact .inr fun _ => sum_eq_zero fun z hz => ite_eq_right (mt (he z hz).mp hx)

omit [Fintype ι] in
theorem quartShift_le (hc : mesh (D.run c) P = B) (hd : C ∈ dark (D.run c) P) (m : ℕ) :
    G.weigh (fun q => quartShift D m G.mass B C q) ≤ 11 * G.mass C ^ 2 := by
  rcases affects D hc hd m with he|he
  · simp only [quartShift,he,TestSet.weigh_sub,TestSet.weigh_mul]
    change 2 * (G.mass (B ∪ C) - G.mass B) * G.pairing B C -
      10 * G.mass (B ∪ C) * G.mass C ≤ _
    exact sub_le_iff_le_add'.mpr (G.shift_cost (hc ▸ dark_off hd : Disjoint B C))
  simp only [quartShift,he,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,
    TestSet.weigh,Weighted.eval_const,zero_mul]
  positivity

omit [Fintype ι] in
theorem quart_shift_sum (c : Toss ι) (P : Finset α) (w : Finset α → ℝ) (m : ℕ) (q : α → ℝ) :
    let B := mesh (D.run c) P
    let u := fun C => flow (masked D m q (B ∪ C)) C
    let A := dark (D.run c) P
    2 * (∑ C ∈ A, (w (B ∪ C) * flow q (B ∪ C)) * u C) =
      (∑ C ∈ A, quartShift D m w B C q) +
      2 * (w B * flow q B) * (flow q univ - flow q B - flow q (skipped D m c P)) +
      12 * ∑ C ∈ A, w (B ∪ C) * u C ^ 2 := by
  dsimp only
  rw [← masked_total,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun C hd => ?_
  have hh : flow q (mesh (D.run c) P ∪ C) = flow q (mesh (D.run c) P) + flow q C :=
    sum_union (dark_off hd)
  rw [hh]
  unfold quartShift
  dsimp only
  rcases masked_cycle D hd m q with h|h <;> rw [h] <;> ring

end Mott.Wind.Resolvent
