module

public import Sweep.SoftPin
public import Sweep.PinScale
public import Mott.Uniform

/-! # Support of the retained network for independent nonuniform probes -/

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

def blend (ι : Type) [Fintype ι] [DecidableEq ι] (S : Spray α) :=
  (fair ι).law.paired S.law

def kept (z : Toss ι × Toss α) := mesh (D.run z.1) (marks z.2)

def portion (B : Finset α) :=
  (blend ι S).eval fun z => flag (kept D z = B)

def positiveSet (S : Spray α) := univ.filter fun x => 0 < S.p x

/-- Every orbit has a possible marking point, and every point can be skipped. -/
def Covers (S : Spray α) :=
  (∀ c, transversal (D.run c) (positiveSet S)) ∧ (∀ x, S.p x < 1)

theorem cover_equiv (h : transversal f (positiveSet S)) (hc : mesh f P = B) :
    mesh f (positiveSet S ∩ B) = B := by
  subst B
  ext z
  rw [mem_mesh]
  constructor
  · rintro ⟨x,hx,he⟩
    exact covers (mem_inter.mp hx).2 he
  intro hz
  obtain ⟨x,hx⟩ := h _ (listed f z)
  obtain ⟨hx,ht⟩ := mem_inter.mp hx
  have he := mem_loop.mp hx
  exact ⟨x,mem_inter.mpr ⟨ht,covers hz he⟩,he.symm⟩

theorem prescribed (h : ∀ x, S.p x < 1) (B : Finset α) :
    ∃ y, marks y = positiveSet S ∩ B ∧ 0 < S.law.w y := by
  let y : Toss α := fun x => decide (x ∈ positiveSet S ∩ B)
  refine ⟨y,by ext; simp [y],?_⟩
  change 0 < ∏ i, S.coin i (y i)
  apply prod_pos
  intro i _
  by_cases hi : i ∈ positiveSet S ∩ B
  · simpa only [coin,y,decide_eq_true_eq,ite_eq_left hi] using (mem_filter.mp (mem_inter.mp hi).1).2
  simpa only [coin,y,decide_eq_true_eq,ite_eq_right hi] using sub_pos.mpr (h i)

theorem portion_pos (hs : Covers D S) (hc : mesh (D.run c) P = B) :
    0 < portion D S B := by
  rw [portion,blend,Weighted.paired_eval]
  refine (fair ι).eval_pos (fun a => S.law.eval_nonneg fun y _ => flag_nonneg _)
    (x := c) ?_
  obtain ⟨y,hy,hp⟩ := prescribed S hs.2 B
  have he : kept D (c,y) = B := by
    change mesh (D.run c) (marks y) = B
    rw [hy,cover_equiv S (hs.1 c) hc]
  exact lt_of_lt_of_le (mul_pos hp (show 0 < flag (kept D (c,y) = B) by rw [flag_one he]; exact one_pos))
    (single_le_sum (f := fun a => S.law.w a * flag (kept D (c,a) = B))
      (fun a ha => mul_nonneg (S.law.nonneg a ha) (flag_nonneg _))
      (show y ∈ S.law.dom from mem_univ _))

theorem supported (hs : Covers D S) (z : Toss ι × Toss α) : 0 < portion D S (kept D z) :=
  portion_pos D S hs (P := marks z.2) (c := z.1) rfl

omit [Fintype ι] in
theorem scale_covers {T : Finset α} (ht : ∀ c, transversal (D.run c) T) (j : ℕ) :
    Covers D (scale T j) := by
  have he : positiveSet (scale T j) = T := by
    ext x
    by_cases h : x ∈ T <;> simp [positiveSet,scale,h]
  refine ⟨by rw [he]; exact ht,fun x => ?_⟩
  unfold scale
  dsimp only
  split
  · have hh := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  exact zero_lt_one

end Mott.Wind.Resolvent
