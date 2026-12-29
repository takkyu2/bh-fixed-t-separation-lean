module

public import Sweep.RoundRisk

/-! # A crossing preserves both marked sets and changes at most two fine arcs -/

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




theorem crossed_mesh (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hn : x ≠ y) (h : P ⊆ U) : mesh f U = mesh g U := by
  ext z
  rw [mem_mesh,mem_mesh]
  exact ⟨he.live_mono ((he.arc_fixed ha hb hn).live.mono h)
    ((he.swap.arc_fixed hb ha hn.symm).live.mono h),
    he.symm.live_mono (ha.live.mono h) (hb.live.mono h)⟩

theorem shard_steady (he : FlipAt f g a b) (hn : x ∉ users f P a b) :
    shard f P x = shard g P x := by
  refine shard_same fun z hz => (he.other z ?_ ?_).symm
  · rintro rfl; exact hn (mem_users.mpr (.inl (mem_shard.mp hz)))
  rintro rfl; exact hn (mem_users.mpr (.inr (mem_shard.mp hz)))

omit [Fintype ι] in
theorem mass_change (hb : D.Built) (he : FlipAt (D.run c) (D.run d) a b)
    (hm : mesh (D.run c) U = mesh (D.run d) U) (hu : ordinary (D.run c) U k) :
    touchMass D U d ≤ touchMass D U c + 2*k := by
  let J := users (D.run c) U a b
  have hj : J ⊆ U := filter_subset _ _
  have ht : ∑ x ∈ U, (selfTouch D U c x - selfTouch D U d x) ≤ 2*(k:ℝ) := by
    rw [← sum_subset hj (fun x _ hx => by
      simp only [selfTouch,shard_steady he hx,sub_self])]
    have hs (x : α) (hx : x ∈ J) : selfTouch D U c x - selfTouch D U d x ≤ (k:ℝ) :=
      (sub_le_self _ (bridges_nonneg D _ _)).trans
        ((bridges_le D _ _).trans (Nat.cast_le.mpr (hu x (hj hx))))
    refine (sum_le_sum hs).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast users_card (D.run c) U a b)
      (Nat.cast_nonneg _)
  have h₁ := touch_balance D hb U c
  rw [hm] at h₁
  rw [sum_sub_distrib] at ht
  linarith only [ht,h₁,touch_balance D hb U d]

theorem pair_return (f : Perm α) (h : a ≠ b) :
    ¬f.SameCycle a b ↔ nextPin f {a,b} b = b := by
  have hd : Disjoint ({b} : Finset α) {a} := by simp [h.symm]
  simpa [Live,singleton_union,pair_comm b a] using (avoids_iff (f := f) hd)

theorem cross_inputs (he : FlipAt f g a b) (h : a ≠ b) :
    g.SameCycle a b ↔ ¬f.SameCycle a b := by
  have ha : Arc f {a,b} a a := .start (by simp)
  have hb : Arc f {a,b} b b := .start (by simp)
  have ht := rerouted he ha hb h
  have hg := pair_return g h.symm
  rw [pair_comm b a,ht] at hg
  rw [pair_return f h]
  constructor
  · intro h'
    have hm := next_mem f hb.mem
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mt hg.mpr (not_not.mpr h'.symm)))
  intro hz
  by_contra hn
  exact h (hz.symm.trans (hg.mp (fun h' => hn h'.symm))).symm

theorem crossed_loop (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hne : x ≠ y) : y ∈ loop g x ↔ y ∉ loop f x := by
  rw [mem_loop,mem_loop]
  have ht : a ≠ b := fun e => hne ((e ▸ ha : Arc f P x b).unique hb)
  have hu := (he.arc_fixed ha hb hne).same
  have hv := (he.swap.arc_fixed hb ha hne.symm).same
  have hh := cross_inputs he ht
  exact ⟨fun h => fun hv' => hh.mp (hu.symm.trans (h.trans hv))
    (ha.same.symm.trans (hv'.trans hb.same)),fun h =>
    hu.trans ((hh.mpr (fun ht => h (ha.same.trans (ht.trans hb.same.symm)))).trans hv.symm)⟩

end Mott.Wind.Resolvent
