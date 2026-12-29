module

public import Sweep.SoftSupport

/-! # The incoming and outgoing potentials after integrating the independent cuts -/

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

def incoming (B : Finset α) (q : α → ℝ) (z : α) :=
  ((blend ι S).eval fun a => entry (D.run a.1) B (marks a.2) q z) / portion D S B

def leaving (B : Finset α) (q : α → ℝ) (z : α) :=
  ((blend ι S).eval fun a => out (D.run a.1) B (marks a.2) q z) / portion D S B

def biasIn (B : Finset α) (q : α → ℝ) (z : α) :=
  (1-S.p z) * incoming D S B q z

theorem cut_average (hp : 0 < portion D S B) (q : α → ℝ) (z : α) :
    portion D S B * biasIn D S B q z =
      (blend ι S).eval fun a => cut (marks a.2) (entry (D.run a.1) B (marks a.2) q) z := by
  rw [biasIn,incoming,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  simp only [blend,Weighted.paired_eval,average_next,Weighted.eval_mul]

theorem leaving_eq (hp : 0 < portion D S B) (q : α → ℝ) (hz : z ∈ B) :
    leaving D S B q z = biasIn D S B q z + q z := by
  rw [leaving,div_eq_iff hp.ne',add_mul,mul_comm (biasIn _ _ _ _ _),cut_average D S hp]
  simp only [step hz,Weighted.eval_add,Weighted.eval_mul]
  rfl

theorem leaving_pair (hg : D.Gate i x y)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (q : α → ℝ) :
    incoming D S B q x = (leaving D S B q (D.left i) + leaving D S B q (D.right i)) / 2 ∧
    incoming D S B q y = (leaving D S B q (D.left i) + leaving D S B q (D.right i)) / 2 := by
  let l := fun c : Toss ι × Toss α => out (D.run c.1) B (marks c.2) q (D.left i)
  let r := fun c : Toss ι × Toss α => out (D.run c.1) B (marks c.2) q (D.right i)
  have hi (d : Toss α) : Ignores {i} (fun c => l (c,d) - r (c,d)) := by
    intro a b h
    by_cases hn : a i = b i
    · rw [h.eq_of_at hn]
    exact contrast (D.toggle i a b h hn) hl hr (marks d) q
  let Q := blend ι S
  have ht : Q.eval (fun c => flag (c.1 i = true) * (l c - r c)) =
      1/2 * (Q.eval l - Q.eval r) := by
    rw [← Q.eval_sub]
    simp only [Q,blend,Weighted.paired_eval]
    rw [Weighted.eval_swap,Weighted.eval_swap (fair ι).law,← Weighted.eval_mul]
    exact S.law.eval_congr fun y _ => (fair ι).independent (hi y) true
  have he (c : Toss ι × Toss α) (z) :
      out (D.run c.1) B (marks c.2) q z = entry (D.run c.1) B (marks c.2) q (D.run c.1 z) :=
    by simp [entry]
  have hx (c : Toss ι × Toss α) : entry (D.run c.1) B (marks c.2) q x =
      l c - flag (c.1 i = true) * (l c - r c) := by
    simp only [l,r,he,hg.left,hg.right,flag]
    split <;> ring
  have hy (c : Toss ι × Toss α) : entry (D.run c.1) B (marks c.2) q y =
      r c + flag (c.1 i = true) * (l c - r c) := by
    simp only [l,r,he,hg.left,hg.right,flag]
    split <;> ring
  change Q.eval (fun c => entry (D.run c.1) B (marks c.2) q x) / portion D S B =
      (Q.eval l / portion D S B + Q.eval r / portion D S B) / 2 ∧
    Q.eval (fun c => entry (D.run c.1) B (marks c.2) q y) / portion D S B =
      (Q.eval l / portion D S B + Q.eval r / portion D S B) / 2
  simp only [hx,hy,Q.eval_add,Q.eval_sub,ht]
  constructor <;> ring

end Mott.Wind.Resolvent
