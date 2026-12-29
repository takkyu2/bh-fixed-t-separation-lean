module

public import Sweep.FirstSeat

/-! # Joint permutation and mode weights in the ideal canonical gas -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def joint (w : X → ℝ) (σ : SnX n) (x : Fin n → X) : ℝ :=
  ∏ i, if x (σ i) = x i then w (x i) else 0

def coeff (w : X → ℝ) (n : ℕ) :=
  (∑ σ : SnX n, ∑ x, joint w σ x) / n.factorial

def restricted (w : X → ℝ) (i : Fin n) (m : ℕ) (a : X) (σ : SnX n) (x : Fin n → X) :=
  if number σ i = m ∧ x i = a then joint w σ x else 0

def rootMass (w : X → ℝ) (i : Fin n) (m : ℕ) (a : X) :=
  ∑ σ, ∑ x, restricted w i m a σ x

omit [Fintype X] in
theorem joint_move (w : X → ℝ) (σ u : SnX n) (x : Fin n → X) :
    joint w (u * σ * u⁻¹) (x ∘ ⇑u⁻¹) = joint w σ x := by
  unfold joint
  rw [← Equiv.prod_comp u]
  simp

theorem root_move (w : X → ℝ) (i j : Fin n) (m : ℕ) (a : X) :
    rootMass w i m a = rootMass w j m a := by
  let u := Equiv.swap i j
  have hu : u i = j := Equiv.swap_apply_left _ _
  let e := (Equiv.mulLeft u).trans (Equiv.mulRight u⁻¹)
  let t : (Fin n → X) ≃ (Fin n → X) := Equiv.arrowCongr u (Equiv.refl X)
  unfold rootMass
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [← Equiv.sum_comp t]
  refine sum_congr rfl fun x _ => ?_
  change _ = restricted w j m a (u * σ * u⁻¹) (x ∘ ⇑u⁻¹)
  rw [← hu]
  simp only [restricted,number_move,joint_move]
  simp

omit [Fintype X] in
theorem restricted_fix (w : X → ℝ) (m : ℕ) (a b : X) (σ : SnX n) (x : Fin n → X) :
    restricted w 0 (m+1) a (first 0 σ) (Fin.cons b x) =
      if b = a then (if m = 0 then w a * joint w σ x else 0) else 0 := by
  by_cases hb : b = a <;> by_cases hm : m = 0 <;>
    simp [restricted,hb,hm,number_fix,joint,Fin.prod_univ_succ]

omit [Fintype X] in
theorem joint_insert (w : X → ℝ) (k : Fin n) (σ : SnX n) (x : Fin n → X) (a : X) :
    joint w (first k.succ σ) (Fin.cons a x) =
      if x k = a then w a * joint w σ x else 0 := by
  rw [joint,Fin.prod_univ_succ,first_zero,Fin.cons_zero,Fin.cons_succ]
  by_cases hx : x k = a
  · rw [ite_eq_left hx,ite_eq_left hx,joint]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : σ j = k
    · simp [hj,hx]
    simp [Equiv.swap_apply_of_ne_of_ne (σ j).succ_ne_zero
      (show (σ j).succ ≠ k.succ by simpa using hj)]
  rw [ite_eq_right hx,ite_eq_right hx,zero_mul]

omit [Fintype X] in
theorem restricted_insert (w : X → ℝ) (k : Fin n) (m : ℕ) (a b : X)
    (σ : SnX n) (x : Fin n → X) :
    restricted w 0 (m+1) a (first k.succ σ) (Fin.cons b x) =
      if b = a then w a * restricted w k m a σ x else 0 := by
  by_cases h : b = a
  · subst b; simp only [restricted,joint_insert,Fin.cons_zero,number_insert]
    split_ifs <;> simp_all
  simp [restricted,h]

end Bose
end Sweep
