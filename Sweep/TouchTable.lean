module

public import Sweep.TouchRow

/-! # An L¹ row estimate on the matrix of contacts between different fine arcs -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def touchTable (P : Finset α) (c : Toss ι) (x y : α) :=
  if y = x then 0 else bridges D (shard (D.run c) P x) (shard (D.run c) P y)

def spanSize (f : Perm α) (P : Finset α) (x : α) : ℝ := #(shard f P x)

def rowMean (s : α → Site L) (Q m : ℕ) (P : Finset α) (c : Toss ι) (x : α) :=
  averageOn (meets D (shard (D.run c) P x)) (touchZone D s Q m P c x)

omit [Fintype ι] in
theorem table_symm (hb : D.Built) (P : Finset α) (c : Toss ι) (x y : α) :
    touchTable D P c x y = touchTable D P c y x := by
  by_cases h : y = x
  · rw [h]
  rw [touchTable,touchTable,ite_eq_right h,ite_eq_right (Ne.symm h),bridges_swap D hb]

omit [Fintype ι] in
theorem table_nonneg (P : Finset α) (c : Toss ι) (x y : α) :
    0 ≤ touchTable D P c x y := by
  unfold touchTable
  split
  · exact le_rfl
  exact bridges_nonneg D _ _

omit [NeZero L] in
theorem touch_entry (hx : x ∈ P) (hy : y ∈ P.erase x)
    (ho : openGood D s Q m P c) (hR : 0 ≤ R) (ht : touchNoise D s Q m P c ≤ R^2) :
    |touchTable D P c x y - rowMean D s Q m P c x * spanSize (D.run c) P y| ≤ R + m := by
  have hh := ho x hx
  let H := reconnect D P x c
  let C := corePart H m (remnant D P x c)
  have hg : touchZone D s Q m P c x = C := by
    rcases hh with h|⟨b,hg⟩
    · exact (chamber_empty _ _ _ _ h).trans h.symm
    exact chamber_good H (c := c) rfl rfl hg
  have hv : |touchFlow D s Q m P c x y| ≤ R := by
    apply le_of_sq_le_sq _ hR
    rw [sq_abs]
    exact (single_le_sum (f := fun y => touchFlow D s Q m P c x y ^ 2)
      (fun _ _ => sq_nonneg _) hy).trans ((single_le_sum
      (f := fun x => ∑ y ∈ P.erase x, touchFlow D s Q m P c x y ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hx).trans ht)
  have he : shard (H.run c) (P.erase x) y = shard (D.run c) P y := close_rest hx rfl hy
  have ha := touch_arc H (c := c) rfl (m := m) rfl hy (shard (D.run c) P x) D
  dsimp only at ha
  rw [he] at ha
  rw [touchTable,ite_eq_right (mem_erase.mp hy).1,rowMean,hg]
  rw [touchFlow,hg] at hv
  exact ha.trans (add_le_add hv le_rfl)

end Mott.Wind.Resolvent
