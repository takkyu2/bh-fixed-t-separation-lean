module

public import Sweep.ShardThin

/-! # A uniform exponential bound for excessive mergers after thinning -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


open Spray
variable (S H R : Spray α) {r : ℝ}


def joins (f : Perm α) (U : Finset α) (k : ℕ) (y : Toss α) : Prop :=
  ∀ B ∈ fragments f (U ∩ marks y), #(B ∩ U) ≤ k

theorem mark_miss (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (A : Finset α) (x : α) (k : ℕ) :
    S.law.event (fun y => k < #A ∧ Disjoint (A.erase x) (marks y)) ≤
      Real.exp (-(k:ℝ)/4) := by
  by_cases h : k < #A
  · simp only [h,true_and,void_law S hr]
    have h₁ : 1-r ≤ Real.exp (-r) := by linarith only [Real.add_one_le_exp (-r)]
    have h₂ : k ≤ #(A.erase x) := by
      have hh : #A ≤ #(insert x (A.erase x)) :=
        card_le_card fun z hz => by by_cases he : z = x <;> simp [he,hz]
      have := card_insert_le x (A.erase x)
      omega
    refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1-r) h₁ _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have := mul_le_mul (show (k:ℝ) ≤ #(A.erase x) by exact_mod_cast h₂) hp
      (by norm_num) (Nat.cast_nonneg _)
    linarith only [this]
  simp [h,Weighted.event_flag,flag,Weighted.eval_const,(Real.exp_pos _).le]

theorem oversized (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (f : Perm α) (U : Finset α) (k : ℕ) :
    S.law.event (fun y => ¬joins f U k y) ≤
      (Fintype.card α:ℝ)^2 * Real.exp (-(k:ℝ)/4) := by
  let A := fun z : α × α => shard f {z.1,z.2} z.1 ∩ U
  refine (S.law.event_union univ (fun z y => k < #(A z) ∧
    Disjoint ((A z).erase z.1) (marks y)) ?_).trans ?_
  · intro y _ h
    unfold joins at h
    push Not at h
    obtain ⟨B,hb,hk⟩ := h
    obtain ⟨a,b,rfl,hd⟩ := fragment_pair hb
    refine ⟨(a,b),mem_univ _,hk,disjoint_left.mpr fun z hz hy => ?_⟩
    obtain ⟨hne,ha⟩ := mem_erase.mp hz
    obtain ⟨ha,hz⟩ := mem_inter.mp ha
    exact disjoint_left.mp hd (mem_erase.mpr ⟨hne,ha⟩) (mem_inter.mpr ⟨hz,hy⟩)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,sq] using
    sum_le_sum (s := univ) fun z _ => mark_miss S hr hp hu (A z) z.1 k

end Mott.Wind.Resolvent
