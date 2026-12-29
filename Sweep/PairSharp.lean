module

public import Sweep.Concentration

/-! # The upper pair probability is at most the squared infinite-cycle density -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem whole_orbit (k : ℕ) (σ : Perm L) (i : Label L) (hi : k < (orbit σ i).card) :
    ((orbit σ i).card:ℝ) ≤
      ∑ j, if k < (orbit σ j).card then (1:ℝ) else 0 := by
  have he : orbit σ i ⊆ univ.filter (fun j => k < (orbit σ j).card) := by
    intro j hj
    have hh : orbit σ i = orbit σ j := Mott.orbit_eq (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,hh ▸ hi⟩
  have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card he)
  rw [sum_boole]
  exact h

theorem pair_square (hl : 3 ≤ L) (k : ℕ) (σ : Perm L) :
    pair σ ≤ (fraction k σ)^2 + (k:ℝ)/((L^3:ℕ):ℝ) := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  have hp : (0:ℝ) < (L^3:ℕ) := Nat.cast_pos.mpr (by omega)
  have hf : Mott.tag σ ≤ (L^3:ℕ) * (fraction k σ)^2 + k := by
    let N := ∑ j, if k < (orbit σ j).card then (1:ℝ) else 0
    have h : ∀ i : Label L, ((orbit σ i).card : ℝ) ≤
        N * (if k < (orbit σ i).card then 1 else 0) + k := by
      intro i
      split
      next h =>
        rw [mul_one]
        exact (whole_orbit k σ i h).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · rw [mul_zero,zero_add]
        exact Nat.cast_le.mpr (by omega)
    rw [Mott.tag,div_le_iff₀ hp]
    refine (sum_le_sum fun i _ => h i).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      fraction]
    unfold N
    field_simp
  rw [Mott.tag_eq hn] at hf
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  change Mott.pair σ * _ ≤ _
  linarith only [hf,Mott.pair_le_one hn σ]


theorem second_upper (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    limsup (P₂ v g) atTop ≤ (θminus v g)^2 := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  obtain ⟨⟨f,hf,ht⟩,_⟩ := ordinary_limits hv hg
  apply ge_of_tendsto (ht.pow 2)
  refine Eventually.of_forall fun k => ?_
  have hu := ((fixed_scatter hv hg k).add ((hf k).pow 2)).add (small_volume_term k)
  rw [zero_add,add_zero] at hu
  rw [← hu.limsup_eq]
  refine limsup_le_limsup ?_ (pair_lower hv' hg').isCoboundedUnder_le hu.isBoundedUnder_le
  filter_upwards [eventually_ge_atTop 3] with L hL
  have ha := avg_mono hv' hg' (pair_square hL k)
  rw [avg_add,avg_const hv' hg'] at ha
  rw [scatter_eq hv' hg']
  change P₂ v g L ≤ _ - (tail v g k L)^2 + (tail v g k L)^2 + _
  rw [sub_add_cancel]
  exact ha

end Sweep
