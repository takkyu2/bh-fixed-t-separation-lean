module

public import Sweep.LaceScore
public import Sweep.SoftPacket

/-! # Recovering moments of the individual cycle current from marked arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}


def traceMoment (f : Perm α) (l q : α → ℝ) (d : ℕ) :=
  ∑ C ∈ loops f, (flow l C)^d * (flow q C)^2

def packets (f : Perm α) (P : Finset α) (l q : α → ℝ) (d : ℕ) :=
  ∑ u : Fin d → P, ∑ a ∈ P, ∑ b ∈ P,
    score l q u a b f * flag (linked f (witnesses u a b))

def independent (f : Perm α) (P : Finset α) (l q : α → ℝ) (d : ℕ) :=
  ∑ u : Fin d → P, ∑ a ∈ P, ∑ b ∈ P, score l q u a b f / (witnesses u a b).card

theorem witness_event (u : Fin d → P) (f : Perm α) (a b : α) :
    linked f (witnesses u a b) ↔ b ∈ loop f a ∧ ∀ i, (u i).val ∈ loop f a := by
  have ha : a ∈ witnesses u a b := mem_insert_self _ _
  have hb : b ∈ witnesses u a b := mem_insert_of_mem (mem_insert_self _ _)
  constructor
  · intro h
    exact ⟨mem_loop.mpr (h a ha b hb),fun i => mem_loop.mpr (h a ha _ (mem_insert_of_mem
      (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))))⟩
  rintro ⟨ht,hu⟩
  have hi (x : α) (hx : x ∈ witnesses u a b) : f.SameCycle a x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact .rfl
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_loop.mp ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_loop.mp (hu i)
  exact fun x hx y hy => (hi _ hx).symm.trans (hi _ hy)

theorem single_sample (f : Perm α) (P : Finset α) (l q : α → ℝ) (a b : α) (d : ℕ) :
    (∑ u : Fin d → P, score l q u a b f * flag (linked f (witnesses u a b))) =
      (flow l (mesh f P ∩ loop f a))^d *
        (arc f P q a * (arc f P q b * flag (b ∈ loop f a))) := by
  rw [← sum_arcs_inside (listed f a) P l,← ticket_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [witness_event,score,ticket,ticket,prod_mul_distrib]
  by_cases h : ∀ i, (u i).val ∈ loop f a
  · rw [and_iff_left h,prod_eq_one (f := fun i => flag ((u i).val ∈ loop f a))
      (fun i _ => flag_one (h i))]
    ring
  have he : (∏ i, flag ((u i).val ∈ loop f a)) = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (flag_zero hi)
  rw [he,flag_zero (show ¬ (b ∈ loop f a ∧ ∀ i, (u i).val ∈ loop f a) from
    fun h' => h h'.2),mul_zero,mul_zero,zero_mul]

theorem packets_eq (f : Perm α) (P : Finset α) (l q : α → ℝ) (d : ℕ) :
    packets f P l q d =
      ∑ C ∈ loops f, flow l (mesh f P ∩ C)^d * (flow q (mesh f P ∩ C))^2 := by
  have h (x : α) (_ : x ∈ P) := listed f x
  rw [packets,sum_comm,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun C hc => ?_
  rw [sum_filter]
  conv_rhs => rw [sq,← sum_arcs_inside hc P q,sum_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [single_sample]
  by_cases hx : x ∈ C
  · rw [ite_eq_left (identify hc hx),flag_one hx,mul_one]
    simp only [identify hc hx,← mul_sum]
  have hn : loop f x ≠ C := fun he => hx (he ▸ own f x)
  rw [ite_eq_right hn,flag_zero hx,mul_zero,zero_mul,mul_zero]

theorem flow_unit (hl : ∀ i, 0 ≤ l i) (hl' : flow l univ ≤ 1) (C : Finset α) :
    flow l C ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg fun i _ => hl i,
    (sum_le_sum_of_subset_of_nonneg (subset_univ C) fun i _ _ => hl i).trans hl'⟩

theorem trace_drop (hl : ∀ i, 0 ≤ l i) (hl' : flow l univ ≤ 1)
    (f : Perm α) (P : Finset α) (q : α → ℝ) (d : ℕ) :
    |traceMoment f l q d - packets f P l q d| ≤ removedPower f P q := by
  rw [traceMoment,packets_eq,← sum_sub_distrib,removedPower,dark,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C hc => ?_)
  by_cases h : Disjoint C P
  · have hh := dark_off (mem_filter.mpr ⟨hc,h⟩ : C ∈ dark f P)
    rw [ite_eq_left h,disjoint_iff_inter_eq_empty.mp hh]
    obtain ⟨h₁,h₂⟩ := flow_unit hl hl' C
    have he : flow q ∅ = 0 := sum_empty
    rw [he,zero_pow (by decide),mul_zero,sub_zero,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h₁ h₂)
  have ht : C ⊆ mesh f P := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    have hx := mem_mesh.mpr (not_not.mp (mt (no_pin _ _ _).mpr h))
    exact fun _ hy => covers hx (mem_loop.mp hy)
  rw [ite_eq_right h,inter_eq_right.mpr ht,sub_self,abs_zero]

end Mott.Wind.Resolvent.Lace
