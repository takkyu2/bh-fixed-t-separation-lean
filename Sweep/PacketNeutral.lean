module

public import Sweep.PacketPlace
public import Sweep.PacketTest
public import Sweep.CubeAction

/-! # Finite return currents as spatial differences of bounded local coefficients -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

open Sweep.Chain
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {Q : ℕ}

variable [DecidableEq X] {K : Matrix X X ℝ} {d : ℝ} {p : X → ℝ}

def hitWeight (K : Matrix X X ℝ) (s : X → Site L) (q : X → ℝ) (d : ℝ) (n : ℕ)
    (z : X) (y : Site L) :=
  reading K d n (fun a => probe y (s a) * q a) z

def hitField (K : Matrix X X ℝ) (s : X → Site L) (q : X → ℝ) (d : ℝ) (n : ℕ) :=
  rootField s (hitWeight K s q d n)

omit [NeZero L] in
theorem reading_shift (hk : Markov K) (hf : Lift K q p L) (hn : n < L)
    (d c : ℝ) (u : X → ℝ) (z : X) :
    reading K d n (fun x => (u x - c)*q x) z = reading K d n (u*q) z := by
  have ht := reading_combination K d univ (fun b : Bool => if b then 1 else -c)
    (fun b => if b then u*q else q) n z
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,↓reduceIte,one_mul,Pi.mul_apply,
    hf.reading_zero hk hn,mul_zero,add_zero,neg_mul,← sub_eq_add_neg,← sub_mul] using ht

theorem hit_tests (hk : Markov K) (hs : UnitRange K s) (hf : Lift K q p L) (hn : n < L)
    (d : ℝ) : action s (cutPacket K d n q) = tests n (hitField K s q d n) := by
  funext f
  change (∑ z, cutPacket K d n q z * (f ∘ s) z) = _
  rw [cut_test,hitField,root_tests]
  refine sum_congr rfl fun z _ => ?_
  rw [← reading_shift hk hf hn d (f (s z))]
  let U := fun o a => probe (s z + o) (s a) * q a
  let c := fun o => f (s z + o) - f (s z)
  have hh := reading_combination K d (ball (0:Site L) n) c U n z
  refine Eq.trans ?_ (hh.trans (sum_congr rfl fun o _ => mul_comm _ _))
  refine hs.reading_local hk (fun y hy => ?_) d
  simp only [c,U,Function.comp_apply,← mul_assoc,← sum_mul,probe_sum hy]

omit [NeZero L] in
theorem hit_size (hk : Markov K) (hf : Lift K q p L) (hs : Crowded s Q)
    (hd : 1/2 ≤ d) (he : d < 1) (n : ℕ) (o x : Site L) :
    |hitField K s q d n o x| ≤ Q * (n:ℝ) := by
  refine root_size hs (Nat.cast_nonneg _) (fun z y => reading_size hk (fun a => ?_) hd he _ _) _ _
  unfold probe flag
  split
  · rw [one_mul]; exact hf.size hk a
  simp

end Mott.Spatial
