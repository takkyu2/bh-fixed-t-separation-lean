module

public import Sweep.GeoDetour

/-! # Distinct two-step alternatives use distinct predecessor decisions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

variable [Fintype S]

def ties (A : S → Finset S) (x : S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :=
  (range n).filter fun i => 2 ≤ (parents A C x i (f (i+1))).card

def extra (A : S → Finset S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) :=
  (track f n)ᶜ.filter (double A f n C)

theorem Shortest.tie (hA : Network A) (h : Shortest A C x f n) (hu : u ∉ track f n)
    (hi : turnAt A f n C u i) : i+1 ∈ ties A x f n C := by
  obtain ⟨hj,h₂⟩ := mem_lit.mp hi.2
  have h₁ := (mem_lit.mp hi.1).2.rev hA
  have hl := h.level (i+1) (by omega)
  have hv : ball A C x (i+1) u := by
    rw [ball]; exact .inr ⟨f i,(h.level i (by omega)).1,h₁⟩
  have hp := (h.level _ hj).previous h₂ hv
  rw [ties,mem_filter,mem_range]
  refine ⟨by omega,?_⟩
  have he : f (i+1) ≠ u := fun e => hu (in_track.mpr ⟨_,by omega,e⟩)
  rw [← card_pair he]
  exact card_le_card (insert_subset (in_parents.mpr ⟨hl,h.path _ (by omega)⟩)
    (singleton_subset_iff.mpr (in_parents.mpr ⟨hp,h₂⟩)))

omit [Fintype S] in
theorem Shortest.unique_turn (hA : Network A) (h : Shortest A C x f n)
    {v : S} (hu : u ∉ track f n) (hv : v ∉ track f n)
    (hi : turnAt A f n C u i) (hi' : turnAt A f n C v i) : u = v := by
  have hj := (mem_lit.mp hi.2).1
  have hm : f (i+1) ∈ track f n := in_track.mpr ⟨_,by omega,rfl⟩
  exact hA.square (fun e => by have := h.route.inj i (by omega) _ hj e; omega)
    (hA.symm (h.path _ (by omega)).1) (h.path _ (by omega)).1
    (mem_lit.mp hi.1).2.1 (mem_lit.mp hi.2).2.1
    (mem_lit.mp hi'.1).2.1 (mem_lit.mp hi'.2).2.1
    (fun e => hu (e.symm ▸ hm)) (fun e => hv (e.symm ▸ hm))

theorem Shortest.extra_le (hA : Network A) (h : Shortest A C x f n) :
    (extra A f n C).card ≤ (ties A x f n C).card := by
  have hex (u : S) (hu : u ∈ extra A f n C) : ∃ i, turnAt A f n C u i :=
    (mem_filter.mp hu).2
  refine card_le_card_of_injOn (fun u => if hu : u ∈ extra A f n C then
    (hex u hu).choose+1 else 0) ?_ ?_
  · intro u hu
    simp only [mem_coe] at hu ⊢
    rw [dite_eq_left hu]
    exact h.tie hA (mem_compl.mp (mem_filter.mp hu).1) (hex u hu).choose_spec
  intro u hu v hv he
  simp only [mem_coe] at hu hv
  simp only [dite_eq_left hu,dite_eq_left hv,Nat.add_right_cancel_iff] at he
  exact h.unique_turn hA (mem_compl.mp (mem_filter.mp hu).1)
    (mem_compl.mp (mem_filter.mp hv).1) (hex u hu).choose_spec (he.symm ▸ (hex v hv).choose_spec)

theorem Shortest.sum_weight (hA : Network A) (h : Shortest A C x f n) :
    share A x f n C ≤ remote A f n C := by
  calc
    _ ≤ (1/2 : ℝ) ^ (ties A x f n C).card := by
      rw [ties,← prod_const,prod_filter]
      refine prod_le_prod₀ (fun _ _ => fraction_nonneg _ _ _ _ _) fun i hi => ?_
      split
      next hc =>
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hc)
      next => exact (h.level _ (mem_range.mp hi)).fraction_le
    _ ≤ (1/2 : ℝ) ^ (extra A f n C).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (h.extra_le hA)
    _ ≤ _ := by
      rw [extra,← prod_const,prod_filter]
      exact prod_le_prod₀ (fun _ _ => ite_nonneg (by norm_num) zero_le_one) fun u _ => h.low hA u

theorem path_bound (hA : Network A) (h : Route A f n) (x : S) :
    avg coin univ (reward A x f n) ≤ tariff A f n := by
  refine le_trans (avg_le coin_valid ?_) (cost hA h)
  intro C _
  unfold reward
  split
  next he => rw [envelope,he.paid hA,one_mul]; exact he.sum_weight hA
  next => exact envelope_pos _ _ _ _

end Sweep.Geo
