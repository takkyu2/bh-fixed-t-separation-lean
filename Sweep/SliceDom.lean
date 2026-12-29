module

public import Sweep.PoleCoercive

/-! # Two positive finite laws over the same local observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


def parts (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (z : A) : Weighted Ω where
  dom := P.dom.filter fun x => G x ∧ Z x = z
  w := P.w
  nonneg x hx := P.nonneg x (mem_filter.mp hx).1

def portionAt (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (z : A) :=
  (P.parts Z G z).total

def sectionAt (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (z : A) :=
  (P.parts Z G z).unit

theorem section_mem {x : Ω} :
    x ∈ (P.sectionAt Z G z).dom ↔ x ∈ P.dom ∧ G x ∧ Z x = z := mem_filter

theorem portion_nonneg (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (z : A) :
    0 ≤ P.portionAt Z G z := total_nonneg _

theorem sum_parts (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (D : Finset A)
    (f : Ω → ℝ) (g : A → ℝ) :
    ∑ z ∈ D, g z * (P.parts Z G z).eval f =
    P.eval (fun x => if G x ∧ Z x ∈ D then g (Z x) * f x else 0) := by
  simp only [parts,eval,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  by_cases he : G x ∧ Z x ∈ D
  · rw [sum_eq_single_of_mem (Z x) he.2,ite_eq_left he,ite_eq_left ⟨he.1,rfl⟩]
    · exact mul_left_comm _ _ _
    intro z _ hn
    rw [ite_eq_right (fun h => hn h.2.symm),mul_zero]
  rw [ite_eq_right he,mul_zero]
  apply sum_eq_zero
  intro z hz
  rw [ite_eq_right (fun h : G x ∧ Z x = z => he ⟨h.1,h.2.symm ▸ hz⟩),mul_zero]

theorem sum_portion (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (D : Finset A) :
    ∑ z ∈ D, P.portionAt Z G z = P.event (fun x => G x ∧ Z x ∈ D) := by
  have hh := P.sum_parts Z G D (fun _ => 1) (fun _ => 1)
  simp only [eval_const,one_mul] at hh
  refine hh.trans (P.eval_congr fun x _ => ?_)
  change _ = flag _
  by_cases hx : G x ∧ Z x ∈ D
  · rw [ite_eq_left hx,flag_one hx]
  rw [ite_eq_right hx,flag_zero hx]

structure Panel (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (W : Weighted A) : Prop where
  pos : ∀ z ∈ W.dom, 0 < W.w z
  bound : ∀ z ∈ W.dom, W.w z ≤ P.portionAt Z G z

namespace Panel

variable (h : Panel P Z G W)
include h

theorem normal (hz : z ∈ W.dom) : (P.sectionAt Z G z).total = 1 :=
  unit_total _ ((h.pos _ hz).trans_le (h.bound _ hz))

theorem occupied (hz : z ∈ W.dom) : (P.sectionAt Z G z).dom.Nonempty := by
  by_contra! he
  have hh := h.normal hz
  simp [total,he] at hh

def factor (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (W : Weighted A) (z : A) :=
  if z ∈ W.dom then W.w z / P.portionAt Z G z else 0

theorem range_factor (z : A) : factor P Z G W z ∈ Set.Icc (0:ℝ) 1 := by
  rw [factor]
  split
  · rename_i he
    exact ⟨div_nonneg (W.nonneg _ he) (portion_nonneg _ _ _ _),
      (div_le_one ((h.pos _ he).trans_le (h.bound _ he))).mpr (h.bound _ he)⟩
  exact ⟨le_rfl,zero_le_one⟩

omit h in
theorem rewrite_eval (P : Weighted Ω) (Z : Ω → A) (G : Ω → Prop) (W : Weighted A)
    (g : A → ℝ) (f : Ω → ℝ) :
    W.eval (fun z => g z * (P.sectionAt Z G z).eval f) =
      P.eval (fun x => if G x then (g (Z x) * factor P Z G W (Z x)) * f x else 0) := by
  refine Eq.trans ?_ ((P.sum_parts Z G W.dom f (fun z => g z * factor P Z G W z)).trans ?_)
  · refine sum_congr rfl fun z hz => ?_
    simp only [factor,ite_eq_left hz,sectionAt,unit_eval,portionAt]
    ring
  refine P.eval_congr fun x _ => ?_
  by_cases hx : Z x ∈ W.dom
  · simp [hx]
  simp [hx,factor]

end Panel

end Mott.Weighted
