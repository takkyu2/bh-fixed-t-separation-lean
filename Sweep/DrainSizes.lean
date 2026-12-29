module

public import Sweep.DrainPrice

/-! # Moving from centered arc integrals to the original rewards -/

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

variable (G : TestSet α) {ρ : ℝ} {F : ℕ}


theorem shard_total (f : Perm α) (P : Finset α) (q : α → ℝ) :
    (∑ x ∈ P, flow q (shard f P x)) = flow q (mesh f P) := by
  rw [← sum_arcs]
  refine sum_bij (fun x _ => nextPin f P x) (fun _ => next_mem f)
    (fun _ _ _ _ h => (nextPin f P).injective h) ?_ (fun _ hx => (shard_flow f hx q).symm)
  intro y hy
  exact ⟨_,next_mem f.symm hy,(next_arrival _ (next_mem f.symm hy)).unique
    (next_arrival f.symm hy).flip⟩

theorem shard_count (hc : mesh f P = B) (hs : C ⊆ B) :
    ∑ x ∈ P, (#(shard f P x ∩ C):ℝ) = #C := by
  have he (A : Finset α) : flow (fun z => flag (z ∈ C)) A = #(A ∩ C) := by
    rw [← filter_mem_eq_inter,← mul_one (#(A.filter (· ∈ C)):ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_congr rfl fun z _ => by by_cases h : z ∈ C <;> simp [flag,h]
  simpa only [he,hc,inter_eq_right.mpr hs] using shard_total f P (fun z => flag (z ∈ C))

theorem shard_all (hc : mesh f P = B) :
    ∑ x ∈ P, (#(shard f P x):ℝ) = #B := by
  simpa only [flow,sum_const,nsmul_eq_mul,mul_one,hc] using shard_total f P (fun _ => 1)

omit [Fintype α] in
theorem drain_share (h : U ⊆ C) (hρ : (#U:ℝ) ≤ ρ*#C) (hp : 0 ≤ ρ) :
    G.mass U ≤ 2*G.weigh (fun p => flow (drain p C) U ^ 2) +
      (#U:ℝ)*(2*ρ/(#C:ℝ)*G.mass C) := by
  have hn : (#U:ℝ) / #C ≤ ρ := by
    rcases C.eq_empty_or_nonempty with hc|hc
    · simpa [hc] using hp
    exact (div_le_iff₀ (by exact_mod_cast hc.card_pos : (0:ℝ) < #C)).mpr hρ
  rw [TestSet.mass,TestSet.mass,← G.weigh_mul,← G.weigh_mul,← G.weigh_mul,← G.weigh_add]
  refine G.mono fun p => ?_
  have he : flow (drain p C) U = flow p U - (#U:ℝ)/#C * flow p C := by
    rw [flow,sum_congr rfl (fun z hz => show drain p C z = p z - averageOn p C from
      ite_eq_left (h hz)),sum_sub_distrib,sum_const,nsmul_eq_mul,averageOn]
    unfold flow; ring
  have ht := mul_le_mul_of_nonneg_right hn (show 0 ≤ (#U:ℝ)/#C * flow p C^2 by positivity)
  rw [he]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht,sq_nonneg (flow p U - 2*((#U:ℝ)*(#C:ℝ)⁻¹)*flow p C)]

omit [Fintype α] in
theorem restore_mean (C : Finset α) (hp : 0 ≤ ρ) :
    (#C:ℝ)*(2*ρ/(#C:ℝ)*G.mass C) ≤ 2*ρ*G.mass C := by
  rcases C.eq_empty_or_nonempty with hc|hc
  · rw [hc,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (G.nonneg _)
  have hn : (0:ℝ) < #C := by exact_mod_cast hc.card_pos
  exact le_of_eq (by field_simp)

end Mott.Wind.Resolvent
