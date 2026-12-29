module

public import Sweep.IsleAccount

/-! # Absorbing the random low-frequency current at a single pin density -/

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

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)

theorem blend_const (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    (blend ι S).eval (fun _ => a) = a := by
  rw [blend,Weighted.paired_eval]
  simp only [Weighted.eval_const,total,Coins.total,mul_one]

def exceptionRate (r : ℝ) (s : α → Site L) (Q m : ℕ) :=
  (blend ι S).event fun a => outlier D r s Q m a.1 (kept D a)

def retainedMass (s : α → Site L) (q₃ : Axis → α → ℝ) :=
  (blend ι S).eval fun a => chargeMass s q₃ (kept D a)

theorem retained_cost (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (ha : bulkRate Q R + 4 * coefficient Q J / t ≤ 1/8)
    (hq : Crowded s Q) (hQ : 1 ≤ Q) (hm : 8*m+3 ≤ L) :
    retainedMass D S s q₃ ≤ 4/3 * ((4 * chargeMass s q₃ univ + spending Q J m t L R) +
      48018 * worst r (univ : Finset α) * exceptionRate D S r s Q m) := by
  have hv := mass_test D S hs hb hr R s q₃ m
  have hg := Weighted.eval_mono (blend ι S) fun a _ =>
    high_vector R hq (fun i z => (hf.2 i a.1 z).1) (kept D a)
  have hh := Weighted.eval_mono (blend ι S) fun a _ =>
    account_fold D S hs hb hr hp hu hf hJ ht hl hR hL ha hq hQ hm
      (c := a.1) (P := marks a.2) (B := kept D a) rfl
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,blend_const,blend_const,Weighted.eval_mul,
    Weighted.eval_mul] at hh
  rw [Weighted.eval_add,blend_const] at hg
  rw [retainedMass,exceptionRate,Weighted.event_flag]
  linarith only [hg,hh,hv]

end Mott.Wind.Resolvent
