module

public import Sweep.WitnessPieces

/-! # Refining by the independent retention of at least one quarter of all pins -/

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




theorem arc_full (f : Perm α) (q : α → ℝ) :
    arcPower f univ q = ∑ x, q x^2 := by
  have h (x) : shard f univ x = {x} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => ((mem_shard.mp hy).stop (mem_univ _)).symm,fun h => h ▸ shard_self f (mem_univ _)⟩
  simp [shard_sum,h,flow]

omit [NeZero L] in
theorem pieces_full (hw : wide f s t q) :
    pieces f q univ = farPower f univ s t q := by
  have h : dark f univ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun C hc => ?_
    obtain ⟨ht,hd⟩ := mem_filter.mp hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mp hd (own _ _) (mem_univ _)
  rw [pieces_eq,h,sum_empty,add_zero]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : reachableFar f univ s t x
  · rw [flag_one he,one_mul]
  have hv : flow q (shard f univ x) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    by_contra hn
    obtain ⟨z,hz,hf⟩ := hw x y (mem_loop.mpr (mem_shard.mp hy).same) hn
    have ht : z ∉ shard f univ x := by
      intro hz
      rw [(mem_shard.mp hz).stop (mem_univ _),sep_self] at hf
      omega
    have := close_complement he hz ht
    omega
  simp [hv]

omit [NeZero L] in
theorem pieces_thin {J : ℝ} (hw : wide f s t q) (hq : ∀ x, |q x| ≤ 1)
    (hr : ∀ x, S.p x = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hJ : 1 ≤ J) (U : Finset α) (k : ℕ) :
    draw S U (pieces f q) ≤ (1+1/J)*pieces f q U +
      markLoss J k*farPower f U s t q + thinError α k := by
  let A := (1+1/J)*pieces f q U + markLoss J k*farPower f U s t q
  let N := 2*48019^2*(Fintype.card α:ℝ)^5
  have ht : 0 ≤ J := by linarith
  have ha : 0 ≤ A := add_nonneg (mul_nonneg (by positivity) (pieces_pos _ _ _))
    (mul_nonneg ((show (0:ℝ) ≤ 2 by norm_num).trans (markLoss_ge hJ k)) (far_nn _ _ _ _ _))
  have hn : 0 ≤ N := by unfold N; positivity
  have he (y : Toss α) : pieces f q (U ∩ marks y) ≤ A + N * flag (¬joins f U k y) := by
    by_cases h : joins f U k y
    · rw [flag_zero (not_not.mpr h),mul_zero,add_zero]
      exact pieces_join hJ hw inter_subset_left h
    rw [flag_one h,mul_one]
    exact (pieces_rough f _ hq).trans (le_add_of_nonneg_left ha)
  refine (S.law.eval_mono fun y _ => he y).trans ?_
  rw [Weighted.eval_add,Weighted.eval_const,total,mul_one,Weighted.eval_mul,← Weighted.event_flag]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (oversized S hr hp hu f U k) hn)

end Mott.Wind.Resolvent
