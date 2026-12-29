module

public import Sweep.TouchEnergy

/-! # Conditioning on the whole exposed arc when assigning rewards to other arcs -/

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




theorem exterior_reward (hb : D.Built) (x : α) (P : Finset α)
    (q : Finset α → Finset α → α → ℝ) :
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      flag (x ∉ B) * arcPower (D.run c) P (q B (loop (D.run c) x))) ≤
    ((fair ι).law.eval fun c =>
      let B := mesh (D.run c) P
      flag (x ∉ B) * energy D B P (q B (loop (D.run c) x))) := by
  have hf (A : Finset α) := second_exposed D hb x P (fun _ I => flag (I = A))
    (fun _ _ => flag_nonneg _) (fun B => q B A)
  have he := sum_le_sum (s := univ) fun A _ => hf A
  simp only [← Weighted.eval_sum,← mul_sum] at he
  simpa [flag,ite_mul] using he

def remainderCost (P : Finset α) (x : α) (c : Toss ι)
    (q : Switches ι α → Finset α → Finset α → α → ℝ) :=
  let R := reconnect D P x c
  let B := remnant D P x c
  arcPower (R.run c) (P.erase x) (q R B (shard (D.run c) P x))

theorem exterior_cost (hb : D.Built) (hx : x ∈ P)
    (q : Switches ι α → Finset α → Finset α → α → ℝ) :
    ((fair ι).law.eval fun c => remainderCost D P x c q) ≤
    ((fair ι).law.eval fun c =>
      let R := reconnect D P x c
      let B := remnant D P x c
      energy R B (P.erase x) (q R B (shard (D.run c) P x))) := by
  let W := (fair ι).law
  let F (c : Toss ι) (R : Switches ι α) B A := arcPower (R.run c) (P.erase x) (q R B A)
  let E (_ : Toss ι) (R : Switches ι α) B A := energy R B (P.erase x) (q R B A)
  have h (c : Toss ι) := select_exit D hx c
  change W.eval (fun c => F c (reconnect D P x c) (remnant D P x c) (shard (D.run c) P x)) ≤
    W.eval (fun c => E c (reconnect D P x c) (remnant D P x c) (shard (D.run c) P x))
  simp only [← h,Weighted.eval_sum]
  exact sum_le_sum fun y _ => exterior_reward _ (redirect_built D hb (swap x y))
    x (P.erase x) (q (redirect D (swap x y)))

end Mott.Wind.Resolvent
