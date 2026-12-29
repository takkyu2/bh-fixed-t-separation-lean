module

public import Sweep.TouchGap

/-! # Cost of the contact observable with any fixed exterior set -/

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




def gapCost (L Q : ℕ) := 66 * (Q:ℝ)^2 * (L:ℝ)^2

theorem gap_energy (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hi : Isolated D B C c) {b : Site L → C} (hg : Compare (live D C c) (place s C) b Q)
    (q : α → ℝ) :
    energy D B P (drain q C) ≤ gapCost L Q * (∑ z ∈ C, q z ^ 2) := by
  let u := field D B P (drain q C)
  let t := (Q:ℝ)^2 * (L:ℝ)^2 * (∑ z ∈ C, q z ^ 2)
  have hp : 0 ≤ t := by unfold t; positivity
  have hd : diff (D.run c) B P u ≤ 32*t := by
    have ht := gap_dual D hb hc hi (flat_field D hb hc (drain q C)) hg q
    unfold u
    rw [dissipation D hb hc] at ht ⊢
    by_contra! h
    have hh := lt_of_le_of_lt (by positivity : 0 ≤ 32*t) h
    have hm := mul_lt_mul_of_pos_right h hh
    unfold t at hm
    linarith only [ht,hm]
  have hh : (∑ z ∈ B, drain q C z ^ 2) ≤ t := by
    refine (drain_square hi.1 q).trans (le_mul_of_one_le_left
      (sum_nonneg fun _ _ => sq_nonneg _) ?_)
    have hl : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hg.1)) (one_le_pow₀ hl)
  rw [corrected D hb hc]
  apply (add_le_add (sum_double B (drain q C) (grad (D.run c) P u)) le_rfl).trans
  unfold diff t u at hd
  unfold t at hh
  unfold u gapCost
  linarith only [hd,hh,sum_nonneg (s := P) (fun z _ => sq_nonneg (field D B P (drain q C) z))]

theorem touch_energy (hb : D.Built) (hc : mesh (D.run c) P = B)
    (A : Finset α) {D' : Switches ι α} (ho : D'.Built) (s : α → Site L) (Q m : ℕ) :
    energy D B P (drain (meets D' A) (chamber D s Q m P B)) ≤ gapCost L Q * #A := by
  have ht : 0 ≤ gapCost L Q := by unfold gapCost; positivity
  dsimp only [chamber]
  split
  · rename_i hh
    obtain ⟨d,hd,b,hg⟩ := hh
    exact (gap_energy D hb hd (core_isolated D hd m) hg _).trans
      (mul_le_mul_of_nonneg_left (meets_square D' ho A _) ht)
  rw [energy_formula D hb hc]
  simpa [drain] using mul_nonneg ht (Nat.cast_nonneg (α := ℝ) #A)

end Mott.Wind.Resolvent
