module

public import Sweep.PowerCost
public import Sweep.LoadExponential
public import Sweep.ProbeBoard

/-! # Particle and hopping loads attached to a single spacetime component -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Short
set_option synthInstance.maxSize 512


variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}
  [NeZero K]

def burden (z : Film S K n m) :=
  1 + ((excess z) + (support z).card + 1).toNat + (moving z).card

theorem initial_burden (z : Film S K n m) (x : S) :
    initial z x ≤ burden z := by
  have ht := Tags.initial_le z x
  have h : (initial z x:ℤ) ≤ 1 + excess z + (support z).card := by exact_mod_cast ht
  unfold burden
  omega

theorem moving_burden (z : Film S K n m) : (moving z).card ≤ burden z :=
  Nat.le_add_left _ _

def peak (G : Vicinity S) (z : Film S K n m) :=
  (pieces G z).sup burden + 1

theorem burden_peak {G : Vicinity S} {z u : Film S K n m}
    (hu : u ∈ pieces G z) : burden u ≤ peak G z :=
  (Finset.le_sup (f := burden) hu).trans (Nat.le_succ _)

theorem initial_peak {z : Film S K n m} {G : Vicinity S} (rz : Routed G z) (x : S) :
    initial z x ≤ peak G z := by
  by_cases h : (0,x) ∈ support z
  · rw [← cover_pieces rz] at h
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
    have he := congrArg (fun p => initial p x) ((mem_pieces rz).mp hu).2.2.2
    change initial (restrictTo _ z) x = initial u x at he
    rw [initial,beginTape,restrictTo,splice_input,ite_eq_left h] at he
    exact (show initial z x = initial u x from he).trans_le
      ((initial_burden _ _).trans (burden_peak hu))
  rw [outside h]
  exact Nat.succ_pos _

def peakWeight (z : Film S K n m) := Real.exp ((burden z:ℝ)/10)

theorem peak_upper (G : Vicinity S) (z : Film S K n m) :
    Real.exp ((peak G z:ℝ)/10) ≤ Real.exp 1 *
      (1 + ∑ u ∈ pieces G z, peakWeight u) := by
  unfold peak
  rcases (pieces G z).eq_empty_or_nonempty with h|h
  · norm_num [h,Real.exp_le_exp]
  obtain ⟨u,hu,he⟩ := exists_mem_eq_sup _ h burden
  rw [he]
  have hs := single_le_sum (s := pieces G z) (f := peakWeight)
    (fun a _ => (Real.exp_pos _).le) hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.trans (le_add_of_nonneg_left zero_le_one)) (Real.exp_pos _).le)
  rw [peakWeight,← Real.exp_add,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith

end Mott.Short
