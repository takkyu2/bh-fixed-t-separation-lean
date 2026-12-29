module

public import Sweep.Bridge
public import Sweep.Area
public import Mott.Gain

/-! # Normalized closing law and deterministic comparison with a tagged trajectory -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem free_generator (L : ℕ) (v : ℝ) :
    -v • H L 0 = v • ∑ e : Edge L, hop e := by
  simp [H]

theorem free_nonneg (hv : 0 ≤ v) (x y : Config L) :
    0 ≤ (v • ∑ e : Edge L, hop e) x y := by
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  exact mul_nonneg hv (sum_nonneg fun _ _ => Mott.move_nonneg _ _ _ _)

theorem seam_nonneg (hv : 0 ≤ v) (hg : 0 ≤ g) (σ : Perm L) : 0 ≤ seam v g σ := by
  rcases hg.eq_or_lt with rfl | h
  · rw [seam,free_generator]
    exact sum_nonneg fun _ _ => Mott.exp_entry_nonneg (free_nonneg hv) _ _
  · rw [seam_eq v h]
    exact Mott.inserted_nonneg (inv_nonneg.mpr h.le) (mul_nonneg hv h.le) σ

theorem Z_pos (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) : 0 < Z L v g := by
  rcases hg.eq_or_lt with rfl | h
  · obtain ⟨x,_⟩ := Mott.occupation_surj (Mott.unitState L)
    rw [Z]
    refine div_pos (sum_pos' (fun _ _ => seam_nonneg hv le_rfl _) ⟨1,mem_univ _,?_⟩)
      (by positivity)
    rw [seam,free_generator]
    exact sum_pos' (fun _ _ => Mott.exp_entry_nonneg (free_nonneg hv) _ _)
      ⟨x,mem_univ _, zero_lt_one.trans_le (Mott.exp_entry_diag (free_nonneg hv) x)⟩
  · rw [Z_eq _ v h]
    exact Mott.Z_pos L (inv_nonneg.mpr h.le) (mul_nonneg hv h.le)

theorem law_nonneg (hv : 0 ≤ v) (hg : 0 ≤ g) (σ : Perm L) : 0 ≤ law v g σ :=
  div_nonneg (seam_nonneg hv hg σ) (mul_nonneg (Nat.cast_nonneg _) (Z_pos L hv hg).le)

theorem law_total (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    ∑ σ : Perm L, law v g σ = 1 := by
  simp only [law,← sum_div,← div_div]
  exact div_self (Z_pos L hv hg).ne'

theorem tail_eq (v : ℝ) (hg : 0 < g) (k L : ℕ) :
    tail v g k L = Mott.Marked.tail L g⁻¹ (v*g) k := by
  unfold tail
  simp_rw [law_eq v hg]
  unfold Mott.Marked.tail
  refine sum_congr rfl fun σ _ => congrArg (fun x => Mott.prob L g⁻¹ (v*g) σ * x) ?_
  unfold fraction Mott.Marked.mass
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold Mott.flag Mott.Long
  rw [show Mott.orbit σ i = orbit σ i from rfl]
  split_ifs <;> rfl

theorem pair_unit (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 3 ≤ L) :
    P₂ v g L ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  constructor
  · exact sum_nonneg fun σ _ => mul_nonneg (law_nonneg hv hg σ) (Mott.pair_nonneg hn σ)
  refine le_trans ?_ (law_total L hv hg).le
  exact sum_le_sum fun σ _ => mul_le_of_le_one_right (law_nonneg hv hg σ) (Mott.pair_le_one hn σ)

theorem fraction_unit (k : ℕ) (σ : Perm L) : fraction k σ ∈ Set.Icc (0:ℝ) 1 := by
  unfold fraction
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun _ _ => by split <;> norm_num)) ?_
  simp [Label]

theorem tail_unit (hv : 0 ≤ v) (hg : 0 ≤ g) (k L : ℕ) :
    tail v g k L ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun σ _ => mul_nonneg (law_nonneg hv hg σ) (fraction_unit k σ).1
  refine le_trans ?_ (law_total L hv hg).le
  exact sum_le_sum fun σ _ => mul_le_of_le_one_right (law_nonneg hv hg σ) (fraction_unit k σ).2

theorem tail_anti (hv : 0 ≤ v) (hg : 0 ≤ g) (L : ℕ) :
    Antitone fun k => tail v g k L := by
  intro j k hj
  apply sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ (law_nonneg hv hg σ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> norm_num1
  omega

theorem pair_fraction (hl : 3 ≤ L) (k : ℕ) (σ : Perm L) :
    pair σ ≤ fraction k σ + (k:ℝ)/((L^3:ℕ):ℝ) := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hl 3; omega
  have hp : (0:ℝ) < (L^3:ℕ) := Nat.cast_pos.mpr (by omega)
  have hf : Mott.tag σ ≤ (L^3:ℕ) * fraction k σ + k := by
    let N := ((L^3:ℕ):ℝ)
    have h : ∀ i : Label L, ((orbit σ i).card : ℝ) ≤
        N * (if k < (orbit σ i).card then 1 else 0) + k := by
      intro i
      split
      · have hb : (orbit σ i).card ≤ L^3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
        rw [mul_one]
        exact (Nat.cast_le.mpr hb).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · rw [mul_zero,zero_add]
        exact Nat.cast_le.mpr (by omega)
    rw [Mott.tag,div_le_iff₀ hp]
    refine (sum_le_sum fun i _ => h i).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      fraction,mul_div_cancel₀ _ hp.ne']
    unfold N
    ring
  rw [Mott.tag_eq hn] at hf
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  change Mott.pair σ * _ ≤ _
  linarith only [hf,Mott.pair_le_one hn σ]

theorem pair_tail (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 3 ≤ L) (k : ℕ) :
    P₂ v g L ≤ tail v g k L + (k:ℝ)/((L^3:ℕ):ℝ) := by
  have h := sum_le_sum (s := univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (pair_fraction hl k σ) (law_nonneg hv hg σ)
  simp only [mul_add,sum_add_distrib,← sum_mul,law_total L hv hg,one_mul] at h
  exact h

end Sweep
