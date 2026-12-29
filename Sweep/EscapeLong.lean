module

public import Sweep.EscapeKernel
public import Sweep.GatherEstimate

/-! # Length forced by a distant closure of a single exposed arc -/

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




omit [Fintype α] [Fintype ι] [NeZero L] in
theorem gap_facts (hf : Embedded D s q₃) (hd : t^2 + 1 ≤ separation (s z) (s x))
    (w : Toss ι) (u : α) (hn : (redirect D (swap x z)).run w u ≠ x) :
    let v := (redirect D (swap x z)).run w u
    (v ≠ z → separation (s u) (s v) ≤ 1) ∧ (v = z → t^2 ≤ separation (s z) (s u)) := by
  let v := (redirect D (swap x z)).run w u
  have hg : swap x z v = D.run w u := by simp [v,redirect,Perm.mul_apply]
  have hh := hf.1 w u
  rw [← hg] at hh
  constructor
  · intro h
    rwa [swap_apply_of_ne_of_ne hn h] at hh
  intro h
  change v = z at h
  rw [h,swap_apply_right] at hh
  have := hd.trans ((sep_triangle _ (s u) _).trans (Nat.add_le_add_left hh _))
  exact Nat.le_of_add_le_add_right this

omit [Fintype ι] [NeZero L] in
theorem gap_long (hf : Embedded D s q₃) (hd : t^2 + 1 ≤ separation (s z) (s x))
    (hc : mesh ((redirect D (swap x z)).run c) P = B) (hx : x ∉ B) (hz : z ∈ B) :
    t^2 + 1 ≤ #(loop ((redirect D (swap x z)).run c) z) := by
  let g := (redirect D (swap x z)).run c
  let A := loop g z
  let r := fun u => (separation (s z) (s u) : ℝ)
  have ha : mesh g A = A := mesh_invariant (loop_closed (listed g z))
  have hh : (∑ u ∈ A, (r (g u) + (if g u = z then ((t:ℝ)^2+1) else 0))) ≤
      ∑ u ∈ A, (r u + 1) := by
    refine sum_le_sum fun u hu => ?_
    have hb : g u ∈ B := (closed hc u).mpr (follow hz (mem_loop.mp hu) fun y => (closed hc y).mpr)
    have he := gap_facts D hf hd c u (fun h => hx (h ▸ hb))
    split
    · rename_i h
      rw [h,show r z = 0 by simp [r],zero_add]
      unfold r
      exact add_le_add_left (by exact_mod_cast he.2 h) _
    rename_i h
    rw [add_zero]
    unfold r g
    exact_mod_cast (sep_triangle _ _ _).trans (Nat.add_le_add_left (he.1 h) (separation (s z) (s u)))
  have hi := rotate ha (fun y => if y = z then ((t:ℝ)^2+1) else 0)
  rw [sum_add_distrib,rotate ha,hi,sum_ite_eq',ite_eq_left (own g z),sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one] at hh
  exact_mod_cast le_of_add_le_add_left hh

end Mott.Wind.Resolvent
