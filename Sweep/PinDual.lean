module

public import Sweep.PinGradient

/-! # Dual bounds by transport on the retained graph -/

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


/-- A test potential is constant on outputs of a free gate. -/
def Flat (B : Finset α) (c : Toss ι) (u : α → ℝ) :=
  ∀ i, D.left i ∈ B → D.right i ∈ B →
    u (D.run c (D.left i)) = u (D.run c (D.right i))

theorem flat_field (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    Flat D B c (field D B P q) := by
  intro i hl hr
  exact (switch_law D hb hc hl hr q).1.trans (switch_law D hb hc hl hr q).2.symm

/-- On each free gate the two excesses may cancel. At a pin only the
arrival side matters, so a separate boundary flux is possible. -/
def Routes (B P : Finset α) (c : Toss ι) (q b k : α → ℝ) :=
  ∀ u, Flat D B c u →
    ∑ z ∈ B, q z * u (D.run c z) =
      (∑ z ∈ B, b z * grad (D.run c) P u z) + ∑ z ∈ P, k z * u z

def work (B P : Finset α) (b k : α → ℝ) :=
  (∑ z ∈ B, b z ^ 2) + ∑ z ∈ P, k z ^ 2

theorem dual_square (hb : D.Built) (hc : mesh (D.run c) P = B)
    {b k : α → ℝ} (hr : Routes D B P c q b k) :
    let u := field D B P q
    (∑ z ∈ B, (grad (D.run c) P u z - b z)^2) + (∑ z ∈ P, (u z - k z)^2) =
      work B P b k := by
  let u := field D B P q
  have hh := dissipation D hb hc q
  rw [hr _ (flat_field D hb hc q),diff] at hh
  dsimp only
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,work]
  simp only [mul_comm (field D _ _ _ _) (k _),mul_comm (grad _ _ _ _) (b _),
    mul_assoc,← mul_sum] at *
  linarith only [hh]

omit [Fintype α] in
theorem sum_double (B : Finset α) (h g : α → ℝ) :
    ∑ z ∈ B, (h z - g z)^2 ≤
      2 * (∑ z ∈ B, h z ^ 2) + 2 * ∑ z ∈ B, g z ^ 2 := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith only [sq_nonneg (h z + g z)]

theorem energy_le (hb : D.Built) (hc : mesh (D.run c) P = B)
    {b k : α → ℝ} (hr : Routes D B P c q b k) :
    energy D B P q ≤ 2 * work B P (fun z => q z - b z) k + 2 * work B P b k := by
  let u := field D B P q
  let v := grad (D.run c) P u
  have h₁ := sum_double B (fun z => q z - b z) (fun z => v z - b z)
  have h₂ := sum_double P k (fun z => k z - u z)
  simp only [sub_sub_sub_cancel_right,sub_sub_cancel] at h₁ h₂
  have he : ∑ z ∈ P, (k z - u z)^2 = ∑ z ∈ P, (u z - k z)^2 :=
    sum_congr rfl fun _ _ => by ring
  rw [he] at h₂
  rw [corrected D hb hc q,← dual_square D hb hc hr]
  unfold work
  dsimp only [v,u] at *
  linarith only [h₁,h₂]

end Mott.Wind.Resolvent
