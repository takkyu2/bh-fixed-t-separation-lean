module

public import Sweep.BraidTurn

/-! # A reversible normalization using the larger contact count of the two wirings -/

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
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}


def strength (U : Finset α) (n : ℕ) (c : Toss ι) (t : ℝ) :=
  (#(mesh (D.run c) U):ℝ)^2 / ((n:ℝ)^2 * t)

def strengthCap (α : Type) [Fintype α] (n : ℕ) (Λ : ℝ) :=
  (Fintype.card α:ℝ)^2 / ((n:ℝ)^2 * Λ)

def highMass (U : Finset α) (Λ : ℝ) (z : α) (c : Toss ι) :=
  max Λ (max (touchMass D U c) (touchMass D U (twistInput D z c)))

def conductance (P U : Finset α) (n : ℕ) (Λ : ℝ) (x y z : α) (c : Toss ι) :=
  flag (encounter D P n x y z c) * strength D U n c (highMass D U Λ z c)

def intensity (P U : Finset α) (n : ℕ) (Λ : ℝ) (x y : α) (c : Toss ι) :=
  ∑ z, conductance D P U n Λ x y z c

omit [Fintype ι] in
theorem encounter_sum (hb : D.Built) (P : Finset α) (n : ℕ) (x y : α) (c : Toss ι) :
    (∑ z, flag (encounter D P n x y z c)) = pairContact D (D.run c) P n x y := by
  rw [pairContact,bridges_swap D hb,bridges,flow]
  conv_rhs => rw [← univ_inter (Mott.Marks.start (D.run c) P n x),
    ← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  unfold encounter meets
  split <;> rename_i h <;> simp [flag,h]

theorem conductance_symmetric (hb : D.Built) (h : P ⊆ U)
    (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (n : ℕ) (Λ : ℝ) (z : α) (c : Toss ι) :
    conductance D P U n Λ x y z (twistInput D z c) = conductance D P U n Λ x y z c := by
  unfold conductance
  by_cases hh : encounter D P n x y z c
  · have he := encounter_flip D hb hx hy hn hh
    have hm := crossed_mesh he (has_arc hx hh.1) (has_arc hy hh.2) hn h
    rw [flag_one hh,flag_one (encounter_preserved D hb hx hy hn hh),strength,strength,hm,
      highMass,twist_twice,highMass,max_comm (touchMass D U c)]
  have hh' : ¬encounter D P n x y z (twistInput D z c) := fun ht => hh
    (by simpa only [twist_twice] using encounter_preserved D hb hx hy hn ht)
  rw [flag_zero hh',flag_zero hh,zero_mul,zero_mul]

omit [Fintype ι] in
theorem strength_bound (hΛ : 0 < Λ) {t : ℝ} (h : Λ ≤ t) (U : Finset α)
    (n : ℕ) (c : Toss ι) :
    0 ≤ strength D U n c t ∧ strength D U n c t ≤ strengthCap α n Λ := by
  unfold strength strengthCap
  have hp := hΛ.trans_le h
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have ht : (#(mesh (D.run c) U):ℝ) ≤ Fintype.card α := Nat.cast_le.mpr (card_le_univ _)
  refine ⟨by positivity, (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) (by positivity)).trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity))

end Mott.Wind.Resolvent
