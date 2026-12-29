module

public import Sweep.CloseProduct

/-! # Second moment of the remaining arcs with a charge depending on an exposed cycle -/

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


theorem closed_energy (hb : D.Built) (hc : mesh (D.run c) P = B) (hn : x ∉ B)
    (w : Finset α → ℝ) (hw : ∀ A, 0 ≤ w A) (q : α → ℝ) :
    let C := (fair ι).law
    let e := fun c => flag (mesh (D.run c) P = B)
    let a := fun c => w (loop (D.run c) x)
    C.eval (fun c => e c * (a c * arcPower (D.run c) P q)) ≤
      C.eval (fun c => e c * (a c * energy D B P q)) := by
  intro C e a
  have hp := chance_pos D hc
  have he : C.eval (fun c => e c * arcPower (D.run c) P q) ≤
      chance D B P * energy D B P q := by
    rw [second D hb hc q]
    exact Weighted.eval_mono _ fun _ _ => le_add_of_nonneg_right (mul_nonneg zero_le_two
      (sq_nonneg _))
  have hh := closed_product D hb hn w (fun U => ∑ z ∈ P, flow q (U z)^2) P
  simp only [← shard_sum] at hh
  apply le_of_mul_le_mul_right _ hp
  refine hh.trans_le ?_
  have ha := C.eval_nonneg (f := fun c => e c * a c) fun _ _ => mul_nonneg
    (flag_nonneg _) (hw _)
  refine (mul_le_mul_of_nonneg_left he ha).trans_eq ?_
  simp only [← mul_assoc,Weighted.eval_right]
  ring

theorem second_exposed (hb : D.Built) (x : α) (P : Finset α)
    (w : Finset α → Finset α → ℝ) (hw : ∀ B A, 0 ≤ w B A) (q : Finset α → α → ℝ) :
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      flag (x ∉ B) * (w B (loop (D.run c) x) * arcPower (D.run c) P (q B))) ≤
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      flag (x ∉ B) * (w B (loop (D.run c) x) * energy D B P (q B))) := by
  let C := (fair ι).law
  let v (c : Toss ι) (B : Finset α) := flag (x ∉ B) * w B (loop (D.run c) x)
  let wrap := fun (F : Toss ι → Finset α → ℝ) c B =>
    flag (mesh (D.run c) P = B) * (v c B * F c B)
  have hh (F : Toss ι → Finset α → ℝ) (c : Toss ι) :
      v c (mesh (D.run c) P) * F c (mesh (D.run c) P) = ∑ B, wrap F c B := by
    unfold wrap
    simpa only [mul_comm (flag _)] using
      (sum_here (D.run c) P (fun B => v c B * F c B)).symm
  let A := fun (c : Toss ι) B => arcPower (D.run c) P (q B)
  let E := fun (_ : Toss ι) B => energy D B P (q B)
  simp only [← mul_assoc]
  change C.eval (fun c => v c (mesh (D.run c) P) * A c (mesh (D.run c) P)) ≤
    C.eval (fun c => v c (mesh (D.run c) P) * E c (mesh (D.run c) P))
  simp only [hh,Weighted.eval_sum]
  refine sum_le_sum fun B _ => ?_
  by_cases hx : x ∈ B
  · simp only [wrap,v,flag_zero (not_not.mpr hx),zero_mul,mul_zero,le_refl]
  by_cases he : ∃ c, mesh (D.run c) P = B
  · obtain ⟨c,hc⟩ := he
    simp only [wrap,v,flag_one hx,one_mul]
    exact closed_energy D hb hc hx _ (hw B) _
  push Not at he
  simp only [wrap,flag_zero (he _),zero_mul,le_refl]

end Mott.Wind.Resolvent
