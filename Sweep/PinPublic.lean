module

public import Sweep.PinRestored

/-! # Exposure identities for observables computed on the retained network -/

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


/-- A weight may depend on the set remaining after deletion. It must vanish
if no wiring in the network realizes that set of live ports. -/
def Allowed (P : Finset α) (w : Finset α → ℝ) :=
  ∀ B, w B ≠ 0 → ∃ c, mesh (D.run c) P = B

theorem fold (P : Finset α) {w : Finset α → ℝ} (hw : Allowed D P w)
    (value : Finset α → ℝ) (F : Finset α → Perm α → ℝ)
    (he : ∀ B c, mesh (D.run c) P = B →
      chance D B P * value B = (fair ι).law.eval (fun a => F B (D.run a))) :
    ((fair ι).law.eval fun a => w (mesh (D.run a) P) * value (mesh (D.run a) P)) =
      (fair ι).law.eval fun a => ∑ B : Finset α, w B * F B (D.run a) := by
  conv_lhs =>
    rw [Weighted.eval_congr _ (fun a _ =>
      (sum_here (D.run a) P (fun B => w B * value B)).symm)]
  rw [Weighted.eval_sum,Weighted.eval_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [Weighted.eval_mul,Weighted.eval_mul,mul_assoc]
  by_cases h : w B = 0
  · rw [h,zero_mul,zero_mul]
  obtain ⟨c,hc⟩ := hw B h
  rw [← he B c hc,mul_comm (value B)]
  rfl

theorem restore_first (P : Finset α) {w : Finset α → ℝ} (hw : Allowed D P w)
    (q : Finset α → α → ℝ) :
    ((fair ι).law.eval fun a =>
      let B := mesh (D.run a) P
      w B * trace D B P (q B)) =
      (fair ι).law.eval fun a =>
        let f := D.run a
        ∑ C ∈ dark f P, w (mesh f P ∪ C) * (∑ z ∈ C, q (mesh f P ∪ C) z) := by
  refine (fold D P hw (fun B => trace D B P (q B)) (fun B f => lost f B P (q B))
    (fun B _ hc => first D hc (q B))).trans ?_
  exact Weighted.eval_congr _ fun a _ => by simpa using sum_lost (D.run a) P w q 1 one_ne_zero

theorem restore_second (hb : D.Built) (P : Finset α) {w : Finset α → ℝ} (hw : Allowed D P w)
    (q : Finset α → α → ℝ) :
    ((fair ι).law.eval fun a =>
      let B := mesh (D.run a) P
      w B * energy D B P (q B)) =
      (fair ι).law.eval fun a =>
        let f := D.run a
        let A := mesh f P
        w A * (∑ z ∈ P, arc f P (q A) z ^ 2) +
          2 * ∑ C ∈ dark f P, w (A ∪ C) * (∑ z ∈ C, q (A ∪ C) z) ^ 2 := by
  refine (fold D P hw (fun B => energy D B P (q B))
    (fun B f => flag (mesh f P = B) * (∑ z ∈ P, arc f P (q B) z ^ 2) +
      2 * lost f B P (q B) ^ 2)
    (fun B _ hc => second D hb hc (q B))).trans ?_
  refine Weighted.eval_congr _ fun a _ => ?_
  let f := D.run a
  let R := fun B => ∑ z ∈ P, arc f P (q B) z ^ 2
  have hs (B : Finset α) : w B * (flag (mesh f P = B) * R B + 2 * lost f B P (q B) ^ 2) =
      (w B * R B) * flag (mesh f P = B) + 2 * (w B * lost f B P (q B) ^ 2) := by ring
  rw [sum_congr rfl (fun B _ => hs B),sum_add_distrib,sum_here f P (fun B => w B * R B),
    ← mul_sum,sum_lost f P w q 2 (by decide)]

end Mott.Wind.Resolvent
