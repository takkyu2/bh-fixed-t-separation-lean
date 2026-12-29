module

public import Sweep.GeoPrefix
public import Sweep.GeoSquare

/-! # Exponential first-arrival spheres on finite periodic cubic graphs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

variable [Fintype S]

def continued (A : S → Finset S) (x : S) (f : ℕ → S) (n k : ℕ) (C : Finset (Finset S)) :=
  reward A x f n C * tree A C x k n (f n)

theorem continued_step (A : S → Finset S) (x : S) (f : ℕ → S) (n k : ℕ) :
    avg coin univ (continued A x f n (k+1)) =
      ∑ z ∈ A (f n), avg coin univ (continued A x (appendAt f n z) (n+1) k) := by
  rw [← avg_sum _ _ _ (fun z => continued A x (appendAt f n z) (n+1) k)]
  refine avg_congr fun C _ => ?_
  rw [continued,tree,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [continued,reward_step,last,mul_assoc]

theorem continued_le (hA : Network A) (x : S) (k : ℕ) (h : Route A f n) :
    avg coin univ (continued A x f n k) ≤
      tariff A f n * series A k (f n) (past f n) := by
  induction k generalizing f n with
  | zero =>
    unfold continued
    simpa only [tree,mul_one,series] using path_bound hA h x
  | succ k ih =>
    rw [continued_step,series,mul_sum,← past_succ]
    refine sum_le_sum fun y hy => ?_
    split
    next he =>
      rw [mul_zero]
      refine le_of_eq ?_
      unfold continued
      simp only [no_repeat he,zero_mul,avg_const]
    next he =>
      have hg := ih (extended h hy he)
      rw [tariff_step,last,same_past le_rfl,mul_assoc] at hg
      exact hg

theorem sphere_le (hA : Network A) (x : S) (n : ℕ) :
    avg coin univ (fun C => ((sphere A C x n).card : ℝ)) ≤ series A n x [] := by
  let f : ℕ → S := fun _ => x
  have h : Route A f 0 := ⟨by omega,by intros; omega⟩
  have he (C : Finset (Finset S)) : Shortest A C x f 0 :=
    ⟨by intro i hi; rw [Nat.eq_zero_of_le_zero hi,layer_zero],by omega⟩
  have hh : continued A x f 0 n = (fun C => ((sphere A C x n).card : ℝ)) := by
    ext C
    rw [continued,reward,ite_eq_left (he C),share]
    simp [f,tree_at_root]
  have ht := continued_le hA x n h
  rw [hh,show tariff A f 0 = 1 by simp [tariff],one_mul] at ht
  exact ht

theorem sphere_decay [AddCommGroup S] (F : Frame A) (x : S) (n : ℕ) :
    avg coin univ (fun C => ((sphere A C x n).card : ℝ)) ≤ initialCost * ratio^n :=
  (sphere_le F.network x n).trans (geometric F x n)

theorem cubic_decay {L : ℕ} [NeZero L] (hl : 19 ≤ L) (x : Mott.Site L) (n : ℕ) :
    avg coin univ (fun C => ((sphere (hood L) C x n).card : ℝ)) ≤
      1610826746 * (9999/10000:ℝ)^n := sphere_decay (torus hl) x n

end Sweep.Geo
