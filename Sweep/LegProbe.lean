module

public import Sweep.VisitJoint

/-! # A two-label measurement of physical endpoints and its local variation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


/-- The two tested labels can be read at both ends of a full thermal period. -/
def sensor (A : S → S → ℝ) (x y : Fin p) (q : Tip S p) :=
  A (place q.1 x) (place q.1 (q.2 x)) * A (place q.1 y) (place q.1 (q.2 y))

variable {A : S → S → ℝ} {x y : Fin p} {q : Tip S p}

omit [NeZero p] [DecidableEq S] in
theorem sensor_unit (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p) (q : Tip S p) :
    |sensor A x y q| ≤ 1 := by
  rw [sensor,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hA _ _)).trans (hA _ _)

namespace Ticket

omit [DecidableEq S] [NeZero p] in
theorem few_hits (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (q : Tip S p) (x : Fin p) : ∑ i, flag ((F i).Touch q.1 x) ≤ 1 := by
  by_cases h : ∃ i, (F i).Touch q.1 x
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => flag_zero fun hh =>
      disjoint_left.mp (ha j i hj) hh.inside hi.inside)]
    exact (flag_unit _).2
  push Not at h
  simp [flag_zero (h _)]

omit [DecidableEq S] in
theorem sensor_move (D : Ticket S) (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p) (q : Tip S p) :
    |sensor A x y (D.act q) - sensor A x y q| ≤
       2*(flag (D.Touch q.1 x) + flag (D.Touch q.1 y)) := by
  have ht := (abs_sub _ _).trans (add_le_add
    (sensor_unit hA x y (D.act q)) (sensor_unit hA x y q))
  by_cases hx : D.Touch q.1 x
  · rw [flag_one hx]
    linarith only [ht,flag_nonneg (D.Touch q.1 y)]
  by_cases hy : D.Touch q.1 y
  · rw [flag_one hy]
    linarith only [ht,flag_nonneg (D.Touch q.1 x)]
  rw [sensor,sensor,← D.outside q x hx,← D.outside q y hy,flag_zero hx,flag_zero hy]
  change |sensor A x y (D.act q) - sensor A x y (D.act q)| ≤ _
  simp

def monitor (A : S → S → ℝ) (x y : Fin p) (N : Wiring p → ℝ) (q : Tip S p) :=
  sensor A x y q * (N q.2 - 1/2)

omit [NeZero p] [DecidableEq S] in
theorem centered {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1) (σ : Wiring p) :
    |N σ - 1/2| ≤ 1/2 := by
  rw [abs_le]
  constructor <;> linarith only [(hN σ).1,(hN σ).2]

omit [NeZero p] [DecidableEq S] in
theorem monitor_le {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p) (q : Tip S p) :
    |monitor A x y N q| ≤ 1/2 := by
  rw [monitor,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sensor_unit hA x y q)).trans (centered hN _)

end Ticket

end Mott
