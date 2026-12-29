module

public import Sweep.RoundStart

/-! # Only a single terminal fine arc can overhang the stopped prefix -/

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




theorem rounded_bound (h : P ⊆ U) (hf : ordinary f U F) (x : α) (n : ℕ) :
    #(rounded f P U n x \ Mott.Marks.start f P n x) ≤ F := by
  let A := rounded f P U n x \ Mott.Marks.start f P n x
  rcases A.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · change #A ≤ F; rw [he,card_empty]; exact Nat.zero_le _
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  have ht := mem_shard.mp (prefix_cross h ha hz hn)
  refine (card_le_card ?_).trans (hf a (mem_inter.mp ha).2)
  intro w hw
  obtain ⟨hw,hn'⟩ := mem_sdiff.mp hw
  obtain ⟨b,hb,hw⟩ := mem_biUnion.mp hw
  have hh := ht.unique (mem_shard.mp (prefix_cross h hb hw hn'))
  rw [hh]
  exact hw

omit [Fintype ι] in
theorem bridges_nested (A : Finset α) (h : B ⊆ C) (ht : #(C \ B) ≤ F) :
    bridges D A B ≤ bridges D A C ∧ bridges D A C ≤ bridges D A B + F := by
  have he : bridges D A C = bridges D A B + bridges D A (C \ B) := by
    unfold bridges flow
    rw [add_comm,sum_sdiff h]
  rw [he]
  exact ⟨le_add_of_nonneg_right (bridges_nonneg D _ _),add_le_add le_rfl
    ((bridges_le D _ _).trans (Nat.cast_le.mpr ht))⟩

omit [Fintype ι] in
theorem bridges_expand (hb : D.Built) (h : A ⊆ U) (h' : B ⊆ V)
    (he : #(U \ A) ≤ F) (he' : #(V \ B) ≤ F) :
    |bridges D U V - bridges D A B| ≤ 2 * F := by
  have ha := bridges_nested D U h' he'
  have hb' := bridges_nested D B h he
  rw [bridges_swap D hb B A,bridges_swap D hb B U] at hb'
  rw [abs_of_nonneg (sub_nonneg.mpr (hb'.1.trans ha.1))]
  linarith only [ha.2,hb'.2]

omit [Fintype α] in
theorem expanded_size (h : A ⊆ U) (he : #(U \ A) ≤ F) :
    (#A:ℝ) ≤ #U ∧ (#U:ℝ) ≤ #A + (F:ℝ) := by
  have hh := card_sdiff_add_card_eq_card h
  exact ⟨Nat.cast_le.mpr (card_le_card h),by exact_mod_cast (show #U ≤ #A + F by omega)⟩

end Mott.Wind.Resolvent
