module

public import Sweep.PinTouch

/-! # Unconditional energy and trace with the contact criterion -/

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


def possible (P B : Finset α) := flag (∃ c, mesh (D.run c) P = B)

omit [Fintype ι] in
theorem possible_self (P : Finset α) (c : Toss ι) :
    possible D P (mesh (D.run c) P) = 1 := flag_one ⟨_,rfl⟩

theorem admissible (P : Finset α) (w : Finset α → ℝ) :
    Allowed D P (fun B => possible D P B * w B) := by
  intro B h
  by_contra hn
  apply h
  change possible D P B * w B = 0
  rw [possible,flag_zero hn,zero_mul]

def fringe (P : Finset α) (c : Toss ι) : Finset (Finset α) :=
  (dark (D.run c) P).filter fun C => ∃ i, Probe.Meets D i (mesh (D.run c) P) C

theorem sum_fringe (hb : D.Built) (P : Finset α) (c : Toss ι) (F : Finset α → ℝ) :
    (∑ C ∈ dark (D.run c) P, possible D P (mesh (D.run c) P ∪ C) * F C) =
      ∑ C ∈ fringe D P c, F C := by
  rw [fringe,sum_filter]
  refine sum_congr rfl fun C h => ?_
  rw [possible,propext (feasible D hb h)]
  simp [flag]

theorem full_first (hb : D.Built) (P : Finset α) (w : Finset α → ℝ)
    (q : Finset α → α → ℝ) :
    ((fair ι).law.eval fun a =>
      let B := mesh (D.run a) P
      w B * trace D B P (q B)) =
      (fair ι).law.eval fun a =>
        let A := mesh (D.run a) P
        ∑ C ∈ fringe D P a, w (A ∪ C) * (∑ z ∈ C, q (A ∪ C) z) := by
  have h := restore_first D P (admissible D P w) q
  simp only [possible_self,one_mul] at h
  refine h.trans (Weighted.eval_congr _ fun a _ => ?_)
  simp only [mul_assoc]
  exact sum_fringe D hb P a (fun C =>
    w (mesh (D.run a) P ∪ C) * (∑ z ∈ C, q (mesh (D.run a) P ∪ C) z))

theorem full_second (hb : D.Built) (P : Finset α) (w : Finset α → ℝ)
    (q : Finset α → α → ℝ) :
    ((fair ι).law.eval fun a =>
      let B := mesh (D.run a) P
      w B * energy D B P (q B)) =
      (fair ι).law.eval fun a =>
        let f := D.run a
        let A := mesh f P
        w A * (∑ z ∈ P, arc f P (q A) z ^ 2) +
          2 * ∑ C ∈ fringe D P a, w (A ∪ C) * (∑ z ∈ C, q (A ∪ C) z) ^ 2 := by
  have h := restore_second D hb P (admissible D P w) q
  simp only [possible_self,one_mul] at h
  refine h.trans (Weighted.eval_congr _ fun a _ => ?_)
  simp only [mul_assoc]
  refine congrArg (_ + ·) (congrArg ((2 : ℝ) * ·) ?_)
  exact sum_fringe D hb P a (fun C =>
    w (mesh (D.run a) P ∪ C) * (∑ z ∈ C, q (mesh (D.run a) P ∪ C) z) ^ 2)

end Mott.Wind.Resolvent
