module

public import Sweep.PacketEvent

/-! # A closed averaged inequality for the long wavelengths at every return cutoff -/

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


def retainedLow (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) :=
  (blend ι S).eval fun a => partialMass R s q₃ (kept D a)

def packetMean (r R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (m t : ℕ) :=
  (blend ι S).eval fun a => packetTerms D r R s q₃ m t a.1 (marks a.2)

theorem packet_mean (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L)
    (hR : 0 < R) (hL : R ≤ L) (hq : Crowded s Q) (hQ : 1 ≤ Q) (hm : 8*m+3 ≤ L) :
    retainedLow D S R s q₃ ≤
      4 * partialMass R s q₃ univ + packetMean D S r R s q₃ m t +
      packetRate Q J t R * (islandPrice Q m * (L:ℝ)^3 + 2 * retainedMass D S s q₃) +
      48018 * worst r (univ : Finset α) * exceptionRate D S r s Q m := by
  have hv := mass_test D S hs hb hr R s q₃ m
  have hh := Weighted.eval_mono (blend ι S) fun a _ =>
    packet_all D S hs hb hr hp hu hf hJ ht hl hR hL hq hQ hm
      (c := a.1) (P := marks a.2) (B := kept D a) rfl
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,blend_const,Weighted.eval_mul,
    Weighted.eval_add,blend_const,Weighted.eval_mul,Weighted.eval_mul] at hh
  rw [exceptionRate,Weighted.event_flag]
  exact hv.trans hh

end Mott.Wind.Resolvent
