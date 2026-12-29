module

public import Sweep.WaveDual

/-! # Walking a test pairing along a shortest lattice path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


variable {b : ℕ} [NeZero b]


open Trial
variable {u v : Site L} {l j : ℕ} {f g : Root τ L K n m d → ℝ}
open scoped Fin.NatCast


omit [NeZero L] in
theorem short_edge (e : Mott.Edge L) : separation (src e) (dst e) ≤ 1 := by
  obtain ⟨x,i,b⟩ := e
  have he := (ahead_sep x x i).2
  rw [sep_self] at he
  cases b
  · exact (sep_symm _ _).trans_le he
  exact he

omit [NeZero L] in
theorem diameter_le (x y : Site L) : separation x y ≤ 3*L := by
  refine (sum_le_sum (s:=univ) (g:=fun _ : Axis => L)
    (fun _ _ => le_trans (min_le_right _ _) (Nat.sub_le _ _))).trans_eq ?_
  simp [Axis]

theorem walk_bound {c d : ℝ} (f : Site L → ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ u v, separation u v ≤ 1 → |f u-f v| * d ≤ c)
    (x y : Site L) (k : ℕ) (hk : separation x y ≤ k) :
    |f x-f y| * d ≤ k*c := by
  induction k generalizing x with
  | zero =>
    rw [sep_zero_iff.mp (Nat.eq_zero_of_le_zero hk)]
    simp
  | succ k ih =>
    by_cases he : x = y
    · rw [he,sub_self,abs_zero,zero_mul]
      positivity
    obtain ⟨e,he',ht,_⟩ := step_toward he
    have hv : separation x (dst e) ≤ 1 := he' ▸ short_edge e
    refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (f (dst e)) _) hd).trans ?_
    rw [add_mul,Nat.cast_succ,add_mul,one_mul,add_comm _ c]
    exact add_le_add (h _ _ hv) (ih _ (by omega))

theorem negative_length (v : Site L) : separation 0 (-v) = separation 0 v := by
  rw [← zero_sub v,off_distance,sep_symm]

end Mott.Scene
