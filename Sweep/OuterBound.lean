module

public import Sweep.OuterTrace

/-! # An exposed loop can test the trace elsewhere -/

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




def sees (x : α) (w : Toss ι → ℝ) :=
  ∀ c d, (∀ u ∈ loop (D.run c) x, D.run c u = D.run d u) → w c = w d

omit [Fintype ι] in
theorem sees.outside {w : Toss ι → ℝ} (ha : sees D x w) (hx : x ∉ B) : Exterior D B w := by
  intro c d hc he
  exact ha c d fun u hu => he u fun h => hx (hc ▸ covers (hc.symm ▸ h : u ∈ mesh (D.run c) B)
    (mem_loop.mp hu).symm)

def charged (x z : α) (r : ℝ) (a : Toss ι × Toss α) :=
  let B := mesh (D.run a.1) (insert z (marks a.2))
  x ∉ B ∧ z ∉ kept D a ∧ kernelTrace D S B (source z) ≤ r

theorem charge_bound (hb : D.Built) (hs : Covers D S) (hr : 0 ≤ r)
    {w : Toss ι → ℝ} (ha : sees D x w) (hw : ∀ c, 0 ≤ w c) (z : α) :
    (blend ι S).eval (fun a => w a.1 * flag (charged D S x z r a)) ≤
      r * (fair ι).law.eval w := by
  let G := (univ : Finset (Finset α)).filter fun B =>
    x ∉ B ∧ z ∈ B ∧ kernelTrace D S B (source z) ≤ r
  let v := fun a : Toss ι × Toss α => mesh (D.run a.1) (insert z (marks a.2))
  have he (a : Toss ι × Toss α) :
      w a.1 * flag (charged D S x z r a) =
        ∑ B ∈ G, w a.1 * lost (D.run a.1) B (marks a.2) (source z) := by
    have ht (B) (hB : B ∈ G) (hn : B ≠ v a) :
        w a.1 * lost (D.run a.1) B (marks a.2) (source z) = 0 := by
      rw [lost_flag (mem_filter.mp hB).2.2.1,flag_zero (fun h => hn h.1.symm),mul_zero]
    have hz : z ∈ v a := marked _ _ (mem_insert_self _ _)
    by_cases h : v a ∈ G
    · obtain ⟨hx,_,hu⟩ := (mem_filter.mp h).2
      rw [sum_eq_single_of_mem (v a) h ht,lost_flag hz]
      change _ * flag (x ∉ v a ∧ z ∉ kept D a ∧ kernelTrace D S (v a) (source z) ≤ r) =
        _ * flag (v a = v a ∧ z ∉ kept D a)
      simp only [hx,hu,not_false_eq_true,true_and,and_true]
    have hc : ¬ charged D S x z r a :=
      fun h' => h (mem_filter.mpr ⟨mem_univ _,h'.1,hz,h'.2.2⟩)
    rw [flag_zero hc,mul_zero,sum_eq_zero fun B hB => ht B hB (fun he => h (he ▸ hB))]
  have hl (B) (hB : B ∈ G) :
      (blend ι S).eval (fun a => w a.1 * lost (D.run a.1) B (marks a.2) (source z)) ≤
        r * (blend ι S).eval (fun a => w a.1 * flag (kept D a = B)) := by
    obtain ⟨hx,hz,ht⟩ := (mem_filter.mp hB).2
    rw [exterior_trace D S hb hs hz (sees.outside D ha hx)]
    exact mul_le_mul_of_nonneg_right ht (Weighted.eval_nonneg _ fun a _ =>
      mul_nonneg (hw _) (flag_nonneg _))
  simp only [he,Weighted.eval_sum]
  refine (sum_le_sum hl).trans ?_
  rw [← mul_sum,← Weighted.eval_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  have hi : (blend ι S).eval (fun a => w a.1) = (fair ι).law.eval w := by
    simp only [blend,Weighted.paired_eval,Weighted.eval_const,total,mul_one]
  rw [← hi]
  refine Weighted.eval_mono _ fun a _ => ?_
  simp only [flag,mul_ite,mul_one,mul_zero,sum_ite_eq]
  split
  · exact le_rfl
  exact hw _

end Mott.Wind.Resolvent
