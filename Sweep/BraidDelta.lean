module

public import Sweep.BraidWeight

/-! # Worst case intensity and the perturbation from symmetrizing the rate -/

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


theorem conductance_pos (hΛ : 0 < Λ) (P U : Finset α) (n : ℕ)
    (x y z : α) (c : Toss ι) : 0 ≤ conductance D P U n Λ x y z c :=
  mul_nonneg (flag_nonneg _) (strength_bound D hΛ (le_max_left _ _) U n c).1

theorem conductance_le (hΛ : 0 < Λ) (P U : Finset α) (n : ℕ)
    (x y z : α) (c : Toss ι) :
    conductance D P U n Λ x y z c ≤ flag (encounter D P n x y z c) * strengthCap α n Λ :=
  mul_le_mul_of_nonneg_left (strength_bound D hΛ (le_max_left _ _) U n c).2 (flag_nonneg _)

omit [Fintype ι] in
theorem encounter_le (hb : D.Built) (P : Finset α) (n : ℕ) (x y : α) (c : Toss ι) :
    (∑ z, flag (encounter D P n x y z c)) ≤ (n:ℝ) := by
  rw [encounter_sum D hb,pairContact]
  exact (bridges_le D _ _).trans (Nat.cast_le.mpr (start_bound _ _ _ _))

theorem intensity_bound (hb : D.Built) (hΛ : 0 < Λ) (P U : Finset α)
    (n : ℕ) (x y : α) (c : Toss ι) :
    0 ≤ intensity D P U n Λ x y c ∧ intensity D P U n Λ x y c ≤ n * strengthCap α n Λ := by
  refine ⟨sum_nonneg fun _ _ => conductance_pos D hΛ _ _ _ _ _ _ _,
    (sum_le_sum (s := univ) fun z _ => conductance_le D hΛ P U n x y z c).trans ?_⟩
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (encounter_le D hb _ _ _ _ _) (by unfold strengthCap; positivity)

omit [Fintype ι] in
theorem strength_shift (hΛ : 0 < Λ) (hn : 0 < n) {t t' : ℝ} (ht : Λ ≤ t) (ht' : t ≤ t')
    (hu : t' ≤ t + 2*k) (U : Finset α) (c : Toss ι) :
    |strength D U n c t' - strength D U n c t| ≤ strengthCap α n Λ * (2*k/Λ) := by
  have hp := hΛ.trans_le ht
  have hp' := hp.trans_le ht'
  have he : strength D U n c t - strength D U n c t' =
      strength D U n c t' * ((t'-t)/t) := by
    unfold strength; field_simp
  rw [abs_sub_comm,he,abs_mul,abs_of_nonneg (strength_bound D hΛ (ht.trans ht') U n c).1,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht') hp.le)]
  refine mul_le_mul (strength_bound D hΛ (ht.trans ht') _ _ _).2 ?_
    (div_nonneg (sub_nonneg.mpr ht') hp.le) (by unfold strengthCap; positivity)
  exact (div_le_div_of_nonneg_right (by linarith : t'-t ≤ 2*k) hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hΛ ht)

theorem high_delta (hb : D.Built) (hΛ : 0 < Λ) (hn : 0 < n)
    (ht : Λ ≤ touchMass D U c) (h : P ⊆ U) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (hu : ordinary (D.run c) U k) (z : α) :
    |conductance D P U n Λ x y z c -
      flag (encounter D P n x y z c) * strength D U n c (touchMass D U c)| ≤
    flag (encounter D P n x y z c) * (strengthCap α n Λ * (2*k/Λ)) := by
  rw [conductance,← mul_sub,abs_mul,abs_of_nonneg (flag_nonneg _)]
  by_cases hr : encounter D P n x y z c
  swap; · simp only [flag_zero hr,zero_mul,le_refl]
  have he := encounter_flip D hb hx hy hne hr
  have hm := crossed_mesh he (has_arc hx hr.1) (has_arc hy hr.2) hne h
  have hd := mass_change D hb he hm hu
  refine mul_le_mul_of_nonneg_left (strength_shift D hΛ hn ht
    ((le_max_left _ _).trans (le_max_right _ _)) ?_ U c) (flag_nonneg _)
  have h₁ : touchMass D U c ≤ touchMass D U c + 2*k := le_add_of_nonneg_right (by positivity)
  exact max_le (ht.trans h₁) (max_le h₁ hd)

end Mott.Wind.Resolvent
