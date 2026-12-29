module

public import Sweep.SoftLaw
public import Sweep.PinDual

/-! # Testing the renewal equation against arbitrary functions constant across free exits -/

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


open Spray

variable (S : Spray α)

theorem flat_incoming (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) : Flat D B c (incoming D S B q) := by
  intro i hl hr
  exact (incoming_pair D S hs hb hc hl hr q).1.trans (incoming_pair D S hs hb hc hl hr q).2.symm

def imbalance (B : Finset α) (q : α → ℝ) (c : Toss ι) (z : α) :=
  biasIn D S B q z + q z - incoming D S B q (D.run c z)

theorem weak_law (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) {u : α → ℝ} (hu : Flat D B c u) :
    ∑ z ∈ B, imbalance D S B q c z * u (D.run c z) = 0 := by
  let t := fun z => if z ∈ B then imbalance D S B q c z * u (D.run c z) else 0
  have zero (z : α) (h : ∀ i, z = D.left i ∨ z = D.right i →
      ¬(D.left i ∈ B ∧ D.right i ∈ B)) : t z = 0 := by
    dsimp only [t,imbalance]
    split
    next hz => rw [incoming_single D S hs hb hc q hz h,sub_self,zero_mul]
    rfl
  have no (z : α) (hl : ∀ i, z ≠ D.left i) (hr : ∀ i, z ≠ D.right i) : t z = 0 :=
    zero z fun i h => False.elim (h.elim (hl i) (hr i))
  have ht (i : ι) : t (D.left i) + t (D.right i) = 0 := by
    by_cases h : D.left i ∈ B ∧ D.right i ∈ B
    · obtain ⟨hl,hr⟩ := incoming_pair D S hs hb hc h.1 h.2 q
      dsimp only [t,imbalance]
      rw [ite_eq_left h.1,ite_eq_left h.2,hl,hr,hu i h.1 h.2]
      ring
    have hz (z : α) (hv : z = D.left i ∨ z = D.right i) : t z = 0 := by
      apply zero
      intro j hj
      have e : i = j := by
        rcases hv with rfl|rfl <;> rcases hj with he|he
        · exact hb.first he
        · exact False.elim (hb.separate i j he)
        · exact False.elim (hb.separate j i he.symm)
        · exact hb.second he
      exact e ▸ h
    rw [hz _ (.inl rfl),hz _ (.inr rfl),zero_add]
  have hh := sum_inputs D hb t no
  simp only [ht,sum_const_zero] at hh
  unfold t at hh
  rw [← sum_filter,filter_mem_eq_inter,univ_inter] at hh
  exact hh.symm

theorem current_conservation (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) :
    ∑ z ∈ B, S.p z * incoming D S B q z = ∑ z ∈ B, q z := by
  have h := weak_law D S hs hb hc q (u := fun _ => 1) (fun _ _ _ => rfl)
  simp only [imbalance,biasIn,mul_one,sub_mul,one_mul,sum_sub_distrib,sum_add_distrib,
    rotate hc (incoming D S B q)] at h
  linarith only [h]

end Mott.Wind.Resolvent
