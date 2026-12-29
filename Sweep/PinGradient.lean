module

public import Sweep.PinUnconditional

/-! # Energy as the square of the corrected displacement on the realized wires -/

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


def grad (f : Perm α) (P : Finset α) (u : α → ℝ) (z : α) :=
  u (f z) - cut P u z

def diff (f : Perm α) (B P : Finset α) (u : α → ℝ) :=
  (∑ z ∈ B, grad f P u z ^ 2) + ∑ z ∈ P, u z ^ 2

def tax (B P : Finset α) (q : α → ℝ) (c : Toss ι) (z : α) :=
  if z ∈ B then (entering D B P q z - field D B P q (D.run c z)) ^ 2 else 0

theorem gate_tax (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (i : ι) :
    tax D B P q c (D.left i) + tax D B P q c (D.right i) = bill D B P q i := by
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 q
    rw [tax,tax,ite_eq_left h.1,ite_eq_left h.2,hl,hr,bill,ite_eq_left h]
    unfold entering
    ring
  have hu (z : α) (hz : z = D.left i ∨ z = D.right i) : tax D B P q c z = 0 := by
    unfold tax
    split
    next hv => rw [idle_gate D hb hc q hv hz h,sub_self,zero_pow (by decide)]
    rfl
  rw [hu _ (.inl rfl),hu _ (.inr rfl),bill,ite_eq_right h,zero_add]

theorem corrected (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    energy D B P q =
      (∑ z ∈ B, (q z - grad (D.run c) P (field D B P q) z)^2) +
      ∑ z ∈ P, field D B P q z ^ 2 := by
  have ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → tax D B P q c z = 0 := by
    intro z hl hr
    unfold tax
    split
    next hz =>
      rw [unbranched D hc q hz (fun a _ => hb.other z hl hr a c),entering,sub_self,
        zero_pow (by decide)]
    rfl
  rw [energy,heat,sum_congr rfl (fun i _ => (gate_tax D hb hc q i).symm),sum_inputs D hb _ ht]
  unfold tax
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  refine congrArg (· + _) (sum_congr rfl fun z _ => ?_)
  unfold entering grad
  ring

theorem dissipation (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    diff (D.run c) B P (field D B P q) =
      2 * ∑ z ∈ B, q z * field D B P q (D.run c z) := by
  let u := field D B P q
  have h : energy D B P q = diff (D.run c) B P u +
      energy D B P q - 2 * ∑ z ∈ B, q z * u (D.run c z) := by
    conv_lhs => rw [corrected D hb hc]
    rw [energy_formula D hb hc,diff,mul_sum]
    rw [add_right_comm _ (∑ z ∈ P, u z ^ 2),add_sub_right_comm,← sum_add_distrib,
      ← sum_sub_distrib]
    refine congrArg (· + _) (sum_congr rfl fun z _ => ?_)
    dsimp only [u,grad]
    ring
  exact (show diff (D.run c) B P u =
    2 * ∑ z ∈ B, q z * u (D.run c z) by linarith only [h])

end Mott.Wind.Resolvent
