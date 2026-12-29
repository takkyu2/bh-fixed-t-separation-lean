module

public import Sweep.QuartLedger

/-! # Fourth moment of the retained current, with the diagonal removed circuits isolated -/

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


variable (G : TestSet α) {m : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

def TestSet.darkFourth (f : Perm α) (P : Finset α) :=
  ∑ C ∈ dark f P, G.mass C ^ 2

theorem quart_drift (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (m : ℕ) :
    (blend ι S).eval (fun a => G.mass (kept D a) ^ 2) ≤
      (blend ι S).eval (fun a => G.mass (kept D a) *
        G.weigh (quartCost D S m a.1 (marks a.2)) +
          11 * G.darkFourth (D.run a.1) (marks a.2)) := by
  let W := blend ι S
  let F := fun (a : Toss ι × Toss α) q => G.mass (kept D a) *
    (flow q (kept D a)^2 + 6 * arcPower (D.run a.1) (marks a.2) (masked D m q (kept D a)))
  let H := fun (a : Toss ι × Toss α) q => G.mass (kept D a) *
    quartCost D S m a.1 (marks a.2) q +
      ∑ C ∈ dark (D.run a.1) (marks a.2), quartShift D m G.mass (kept D a) C q
  have hh : W.eval (fun a => G.weigh (F a)) = W.eval (fun a => G.weigh (H a)) := by
    rw [G.eval_swap W F,G.eval_swap W H]
    exact congrArg G.weigh (funext (quart_identity D S hs hb hr G.mass m))
  refine le_trans (W.eval_mono ?_) (hh.le.trans (W.eval_mono ?_))
  · intro a _
    unfold F
    rw [G.weigh_mul,sq]
    exact mul_le_mul_of_nonneg_left (G.mono fun q => le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))) (G.nonneg _)
  intro a _
  unfold H TestSet.darkFourth
  rw [G.weigh_add,G.weigh_mul,G.weigh_sum,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun C hc => quartShift_le D G rfl hc m)

theorem quart_bound (hs : Covers D S) (hb : D.Built) (hr : ∀ z, S.p z = r)
    (m : ℕ) (F : Toss ι × Toss α → ℝ)
    (hf : ∀ a, G.weigh (quartCost D S m a.1 (marks a.2)) ≤ F a + G.mass (kept D a) / 2) :
    (blend ι S).eval (fun a => G.mass (kept D a) ^ 2) ≤
      4 * (blend ι S).eval (fun a => F a ^ 2) +
      44 * (blend ι S).eval (fun a => G.darkFourth (D.run a.1) (marks a.2)) := by
  have he := quart_drift D G S hs hb hr m
  have h (a : Toss ι × Toss α) :
      G.mass (kept D a) * G.weigh (quartCost D S m a.1 (marks a.2)) ≤
        F a ^ 2 + (3/4) * G.mass (kept D a) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (hf a) (G.nonneg (kept D a)),
      sq_nonneg (G.mass (kept D a) - 2 * F a)]
  rw [Weighted.eval_add,Weighted.eval_mul] at he
  have hh := (blend ι S).eval_mono fun a _ => h a
  rw [Weighted.eval_add,Weighted.eval_mul] at hh
  linarith only [he,hh]

end Mott.Wind.Resolvent
