module

public import Sweep.TouchMate

/-! # An L² estimate for centered indicator rewards on the remaining wiring -/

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




omit [Fintype α] in
theorem center_pair (h : C ⊆ B) (q u : α → ℝ) (a : ℝ) :
    (∑ z ∈ B, drain q C z * u z) =
    ∑ z : C, drain q C z * (u z - a) := by
  rw [← sum_subset h (f := fun z => drain q C z * u z) (by
    intro z _ hz; simp [drain,hz])]
  rw [show (∑ z : C, drain q C z * (u z - a)) = ∑ z ∈ C, drain q C z * (u z - a)
    from sum_attach C (fun z => drain q C z * (u z - a))]
  have hz : ∑ z ∈ C, drain q C z = 0 := by
    exact (sum_congr rfl fun z h => ite_eq_left h).trans (average_zero _ _)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]

omit [Fintype ι] in
theorem gap_dual (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) (hu : Flat D B c u)
    {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q) (q : α → ℝ) :
    (∑ z ∈ B, drain q C z * u (D.run c z))^2 ≤
      8 * (Q:ℝ)^2 * (L:ℝ)^2 * (∑ z ∈ C, q z ^ 2) * diff (D.run c) B P u := by
  let w := fun z => u (D.run c z)
  have hk := live_markov D hb (mesh_invariant hi.2.1)
  have hp := hg.poincare hk (datum C w)
  have he : Sweep.Chain.energy (live D C c) (datum C w) ≤
      2 * diff (D.run c) B P u := by
    simpa only [sub_zero] using (outgoing_power D hb hi hu 0).trans_le
      (pin_dirichlet (hc ▸ marked _ _) hi.1 _ _)
  have ht : (∑ z : C, drain q C z ^ 2) ≤ ∑ z ∈ C, q z ^ 2 := by
    exact (sum_attach C (fun z => drain q C z ^ 2)).trans_le (drain_square (Subset.refl C) q)
  rw [center_pair hi.1 q w (Sweep.Chain.center b (datum C w))]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun z : C => drain q C z)
    (fun z : C => w z - Sweep.Chain.center b (datum C w))).trans ?_
  refine (mul_le_mul ht (hp.trans (mul_le_mul_of_nonneg_left he (by positivity)))
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  ring

end Mott.Wind.Resolvent
