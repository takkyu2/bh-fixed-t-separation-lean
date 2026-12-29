module

public import Sweep.LaceResult
public import Sweep.SlotBelow

/-! # Physical label weights on a transverse section of the compressed circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Bead
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {p n m d k : ℕ} {x y : α} {f : Perm α}
  {P C : Finset α} {Z : Fin p ↪ α} {σ : Wiring p} {r t : ℝ}
open Spray


def label (Z : Fin p ↪ α) (x : α) :=
  flag (x ∈ univ.image Z) * (p:ℝ)⁻¹

omit [Fintype α] in
theorem label_pos (Z : Fin p ↪ α) (x : α) : 0 ≤ label Z x :=
  mul_nonneg (flag_nonneg _) (by positivity)

omit [Fintype α] in
theorem label_one (Z : Fin p ↪ α) (x : α) : label Z x ≤ (p:ℝ)⁻¹ :=
  mul_le_of_le_one_left (by positivity) (flag_unit _).2

omit [Fintype α] in
theorem labels (Z : Fin p ↪ α) (C : Finset α) :
    ∑ x ∈ C, flag (x ∈ univ.image Z) = ((sectionLabels Z C).card:ℝ) := by
  have he : (C.filter fun x => x ∈ univ.image Z) = (sectionLabels Z C).image Z := by
    ext x
    simp [sectionLabels]
    constructor
    · rintro ⟨h,a,rfl⟩; exact ⟨a,h,rfl⟩
    rintro ⟨a,h,rfl⟩; exact ⟨h,a,rfl⟩
  rw [Atlas.flag_count C (fun x => x ∈ univ.image Z),he,card_image_of_injective _ Z.injective]

omit [Fintype α] in
theorem section_mass (Z : Fin p ↪ α) (C : Finset α) :
    flow (label Z) C = ((sectionLabels Z C).card:ℝ) / p := by
  simp only [flow,label,← sum_mul,labels,div_eq_mul_inv]

theorem mass_le (Z : Fin p ↪ α) : flow (label Z) univ ≤ 1 := by
  rw [section_mass]
  have hh : sectionLabels Z univ = univ := by ext; simp [sectionLabels]
  rw [hh,card_univ,Fintype.card_fin]
  exact div_self_le_one _

theorem section_trace (Z : Fin p ↪ α) (q : α → ℝ) (f : Perm α) (d : ℕ) :
    Lace.traceMoment f (label Z) q d =
      Recorder.through Recorder.squares (fun k => ((k:ℝ)/p)^d) Z q f := by
  simp only [Lace.traceMoment,Recorder.through,section_mass,Recorder.squares,jet_square]
  rfl

def number (k : ℕ) (σ : Wiring p) :=
  ∑ i, if k < (orbit σ i).card then (1:ℝ) else 0

def included (f : Perm α) (Z : Fin p ↪ α) (P : Finset α) :=
  ((sectionLabels Z (mesh f P)).card:ℝ)

theorem included_eq (f : Perm α) (Z : Fin p ↪ α) (P : Finset α) :
    included f Z P = ∑ i, flag (Live f P (Z i)) := by
  simp only [included,sectionLabels,mem_mesh,flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem included_bounds (f : Perm α) (Z : Fin p ↪ α) (P : Finset α) :
    included f Z P ∈ Set.Icc (0:ℝ) p :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin p).le)⟩

theorem short_charge (h : SectionOf f σ Z) (x : α) (k : ℕ) :
    ∑ i, flag ((orbit σ i).card ≤ k ∧ f.SameCycle x (Z i)) ≤ k := by
  by_cases he : ∃ i, (orbit σ i).card ≤ k ∧ f.SameCycle x (Z i)
  · obtain ⟨i,hi,hh⟩ := he
    have ht (j : Fin p) (_ : j ∈ univ) : flag ((orbit σ j).card ≤ k ∧ f.SameCycle x (Z j)) ≤
        flag (σ.SameCycle i j) := flag_mono fun hj => (h _ _).mp (hh.symm.trans hj.2)
    refine (sum_le_sum ht).trans ?_
    rw [Atlas.flag_count univ (σ.SameCycle i)]
    exact Nat.cast_le.mpr hi
  rw [sum_eq_zero fun i _ => flag_zero (not_exists.mp he i)]
  exact Nat.cast_nonneg _

theorem included_upper (h : SectionOf f σ Z) (P : Finset α) (k : ℕ) :
    included f Z P ≤ number k σ + P.card * (k:ℝ) := by
  have hv (i : Fin p) (_ : i ∈ univ) : flag (Live f P (Z i)) ≤
      (if k < (orbit σ i).card then (1:ℝ) else 0) +
      ∑ x ∈ P, flag ((orbit σ i).card ≤ k ∧ f.SameCycle x (Z i)) := by
    have hn : 0 ≤ ∑ x ∈ P, flag ((orbit σ i).card ≤ k ∧ f.SameCycle x (Z i)) :=
      sum_nonneg fun _ _ => flag_nonneg _
    by_cases ha : k < (orbit σ i).card
    · rw [ite_eq_left ha]; exact le_add_of_le_of_nonneg (flag_unit _).2 hn
    rw [ite_eq_right ha,zero_add]
    by_cases ht : Live f P (Z i)
    · rw [flag_one ht]
      obtain ⟨x,hx,hh⟩ := ht
      refine le_trans ?_ (single_le_sum (fun v _ => flag_nonneg _) hx)
      exact (flag_one (And.intro (le_of_not_gt ha) hh)).symm.le
    rw [flag_zero ht]; exact hn
  rw [included_eq]
  refine (sum_le_sum hv).trans ?_
  rw [sum_add_distrib,sum_comm (s := univ) (t := P)]
  exact add_le_add le_rfl ((sum_le_sum fun x (_ : x ∈ P) =>
    short_charge h x k).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end Mott.Wind.Resolvent.Bead
