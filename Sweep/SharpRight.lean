module

public import Sweep.BondMesh
public import Sweep.Ceilings

/-! # Uniform log(9/7) cutoff and inverse-volume pair probability on every cubic torus -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem beyond_box {k : ℕ} (hv : L^3 ≤ k) : tail v g k L = 0 := by
  have he (σ : Perm L) (j : Label L) : ¬ k < (orbit σ j).card :=
    not_lt.mpr (((card_le_univ _).trans_eq (Fintype.card_fin _)).trans hv)
  simp [tail,fraction,he]

theorem vol_of_tail {A c : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (hl : 3 ≤ L)
    (ha : 0 ≤ A) (hc : 0 < c) (h : ∀ k, tail v g k L ≤ A * Real.exp (-c*(k:ℝ))) :
    P₂ v g L ≤ (A/(1-Real.exp (-c)))/((L^3:ℕ):ℝ) := by
  have hh : (0:ℝ) < (L^3:ℕ) := by exact_mod_cast pow_pos (by omega : 0 < L) 3
  have hu : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [le_div_iff₀ hh]
  calc
    _ ≤ ∑ k ∈ range (L^3), tail v g k L := by
      rw [tail_sum hv hg hl]
      linarith only [(pair_unit hv hg hl).2]
    _ ≤ ∑ k ∈ range (L^3), A * Real.exp (-c*(k:ℝ)) := sum_le_sum fun k _ => h k
    _ ≤ _ := by
      simp_rw [mul_comm (-c),Real.exp_nat_mul]
      rw [← mul_sum,le_div_iff₀ hu,mul_assoc]
      apply mul_le_of_le_one_right ha
      linarith [geom_sum_mul (Real.exp (-c)) (L^3),pow_nonneg (Real.exp_pos (-c)).le (L^3)]

theorem log_range : 0 < Real.log (9/7) ∧ Real.log (9/7) ≤ 1 :=
  ⟨Real.log_pos (by norm_num), (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/7)).trans
    (by norm_num)⟩

theorem right_ge (hv : 0 ≤ v) (hg : 2*v/Real.log (9/7) ≤ g) : v ≤ g := by
  refine le_trans ?_ hg
  rw [le_div_iff₀ log_range.1]
  linarith [mul_le_of_le_one_right hv log_range.2]

theorem right_scale (hv : 0 < v) (hg : 2*v/Real.log (9/7) ≤ g) :
    2*(v*g*(g⁻¹)^2) ≤ Real.log (9/7) := by
  have hp := hv.trans_le (right_ge hv.le hg)
  rw [div_le_iff₀ log_range.1] at hg
  field_simp
  linarith

theorem sharp_exp :
    ∃ A c v₀ : ℝ, 0 < A ∧ 0 < c ∧ 2^45 ≤ v₀ ∧
      ∀ v ≥ v₀, ∀ g ≥ 2*v/Real.log (9/7), ∀ L k : ℕ,
        tail v g k L ≤ A * Real.exp (-c*k) := by
  obtain ⟨R,hR⟩ := Geo.choose_radius
  obtain ⟨δ,B,hδ,_,h⟩ := Mott.Short.sharp_tail hR
  let c := Geo.toll R/2
  let A := (2/Geo.toll R) * (Mott.Catalogue.comparison * Real.exp (1/2))
  have hp := Geo.toll_pos R
  have hc : 0 < c := by unfold c; positivity
  refine ⟨max A (Real.exp (c*19^3)),c,max (2^45) (max B δ⁻¹),
    lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _),hc,le_max_left _ _,?_⟩
  intro v hv g hg L k
  obtain ⟨hv,hB,hg'⟩ := (max_le_iff.mp hv).imp_right max_le_iff.mp
  have hv' : 0 < v := by linarith
  have h₁ := right_ge hv'.le hg
  have h₂ := hv'.trans_le h₁
  by_cases hl : 19 ≤ L
  · have hr : g⁻¹ ≤ δ := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) (hg'.trans h₁)
    rw [tail_eq v h₂]
    refine (h _ (inv_pos.mpr h₂).le hr _ (hB.trans
      (le_mul_of_one_le_right hv'.le (by linarith))) (right_scale hv' hg) L hl k).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left A _) (Real.exp_pos _).le)
    unfold Mott.Short.cycleBound Mott.Book.tailFactor A c
    exact (mul_right_comm _ _ _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right A _) (Real.exp_pos _).le)
  by_cases he : L^3 ≤ k
  · rw [beyond_box he]
    positivity
  refine (tail_unit hv'.le h₂.le k L).2.trans ?_
  rw [← Real.exp_add,Real.one_le_exp_iff]
  have hk : (k:ℝ) ≤ 19^3 := by
    exact_mod_cast (not_le.mp he).le.trans (Nat.pow_le_pow_left (by omega : L ≤ 19) 3)
  linarith [mul_le_mul_of_nonneg_left hk hc.le]

theorem sharp_right :
    ∃ A c v₀ : ℝ, 0 < A ∧ 0 < c ∧ 2^45 ≤ v₀ ∧
      ∀ v ≥ v₀, ∀ g ≥ 2*v/Real.log (9/7),
      (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ A * Real.exp (-c*k)) ∧
        P₂ v g L ≤ (A/(1-Real.exp (-c)))/((L^3:ℕ):ℝ)) ∧
      θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
      ∀ i, Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨A,c,a,hA,hc,ha,h⟩ := sharp_exp
  refine ⟨A,c,max a (10^19),hA,hc,ha.trans (le_max_left _ _),?_⟩
  intro v hv g hg
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  have hp : 0 ≤ v := by linarith
  have hq := right_ge hp hg
  obtain ⟨h₁,h₂,h₃⟩ := vanish_of_exp hp (hp.trans hq) hc (A := A)
    (fun k => Eventually.of_forall fun L => h v hv g hg L k)
  exact ⟨fun L hl => ⟨h v hv g hg L,vol_of_tail hp (hp.trans hq) hl hA.le hc (h v hv g hg L)⟩,
    h₁,h₂,h₃,(insulating (by linarith) (hv'.trans hq)).2⟩

theorem sharp_T0 :
    ∃ S v₀ : ℝ, 2048 ≤ S ∧ 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ 10^19 < 2*v/S ∧
      2*v/S ∈ normal v i ∧ 2*v/S ≤ sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) := by
  obtain ⟨S,a,hs,ha,h⟩ := explicit_T0
  obtain ⟨_,_,b,_,_,_,hc⟩ := sharp_right
  refine ⟨S,max a b,hs,ha.trans (le_max_left _ _),?_⟩
  intro v hv i
  obtain ⟨hv,hb⟩ := max_le_iff.mp hv
  obtain ⟨h₁,h₂,h₃,hn,h₄,h₅,_⟩ := h v hv i
  have he : 2*v/S ∈ macroscopic v := ⟨hn.1.le,hn.2.2⟩
  refine ⟨h₁,h₂,h₃,hn,h₄,h₅,csSup_le ⟨_,macro_subset (by linarith : 0 ≤ v) he⟩ ?_⟩
  intro g hg
  by_contra! hf
  exact (ne_of_gt hg.2) (hc v hb g hf.le).2.1

end Sweep
