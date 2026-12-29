module

public import Sweep.QuartStop

/-! # An explicit fourth moment estimate in terms of single unmarked circuits -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Sweep.Current
variable {δ : ℝ} {i : Axis}

open Spray

variable (S : Spray α)


def retainedFourth (G : TestSet α) :=
  (blend ι S).eval fun a => G.mass (kept D a) ^ 2

def removedFourth (G : TestSet α) :=
  (blend ι S).eval fun a => G.darkFourth (D.run a.1) (marks a.2)

def quartError (r : ℝ) (s : α → Site L) (Q m : ℕ) :=
  (350000 * worst r (univ : Finset α)) ^ 2 * exceptionRate D S (r/4096) s Q m

theorem quart_result (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (i : Axis) :
    let G := quartModes s q₃ R i ha.nonneg
    retainedFourth D S G ≤
      8 * (quartFee Q J m t L R δ (flow (q₃ i) univ) (chargeMass s q₃ univ) ^ 2 +
        quartError D S r s Q m) + 44 * removedFourth D S G := by
  let F := quartFee Q J m t L R δ (flow (q₃ i) univ) (chargeMass s q₃ univ)
  let H := 350000 * worst r (univ : Finset α)
  let E := fun a : Toss ι × Toss α => outlier D (r/4096) s Q m a.1 (kept D a)
  have hv := quart_bound D (quartModes s q₃ R i ha.nonneg) S hs hb hr m
    (fun a => F + H * flag (E a))
    (fun a => quart_stop D S hs hb (c := a.1) (P := marks a.2) rfl hr hp hu hf hq ha i)
  have ht (a) : (F + H * flag (E a)) ^ 2 ≤ 2*F^2 + (2*H^2) * flag (E a) := by
    unfold flag
    split <;> linarith only [sq_nonneg (F-H),sq_nonneg F]
  have hh := (blend ι S).eval_mono (fun a _ => ht a)
  rw [Weighted.eval_add,blend_const,Weighted.eval_mul] at hh
  refine hv.trans (add_le_add ?_ le_rfl)
  rw [quartError,exceptionRate,Weighted.event_flag]
  linarith only [hh]

end Mott.Wind.Resolvent
