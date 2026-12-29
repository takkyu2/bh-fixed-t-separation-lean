module

public import Sweep.GreenComponent
public import Sweep.GreenMixture

/-! # All fixed powers of the physical negative-Sobolev norm, uniformly in side and scale -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} {R v g C D : ℝ}


theorem moment [NeZero L] (hv : 1 ≤ v) (hg : 0 < g) (hc : 0 ≤ C)
    (h : ∀ a : Site L, Mott.Tags.growth (Mott.labelledThermal L g⁻¹ (v*g)) a ≤ C)
    (i : Axis) (s : Finset (Site L)) (p : ℕ) {T : ℝ} (hp : 0 < T)
    (hs : ∑ k ∈ s, green k ≤ T * ((L^3:ℕ):ℝ)) :
    Within v g (fun _ w => (negEnergy s i w)^(p+1))
      ((T*((L^3:ℕ):ℝ))^(p+1) * modeCost v C (p+1)) := by
  have hv' := zero_lt_one.trans_le hv
  have hl := NeZero.pos L
  have hl' : 0 < ((L^3:ℕ):ℝ) := by positivity
  let b := fun k => if k ∈ s then green k / ((L^3:ℕ):ℝ) else 0
  have hb (k) : 0 ≤ b k := by
    unfold b
    split
    · exact div_nonneg (green_pos _).le hl'.le
    exact le_rfl
  have ht : ∑ k, b k ≤ T := by
    rw [show (∑ k, b k) = (∑ k ∈ s, green k) / ((L^3:ℕ):ℝ) by
      simp only [b,← sum_filter,filter_mem_eq_inter,univ_inter,sum_div]]
    exact (div_le_iff₀ hl').mpr hs
  have hu := mix_bound hv'.le hg.le hp hb ht
    (fun k _ w => ‖component i k w‖ ^ 2) (fun _ _ _ => sq_nonneg _)
    (mul_nonneg (pow_nonneg hl'.le _) (modeCost_pos hv' C _).le)
    (fun k => scale_component hv hg hc h i k (p+1))
  rw [mul_pow T,mul_assoc]
  have he {n : ℕ} (w : Word L n) :
      negEnergy s i w = ∑ k, b k * ‖component i k w‖ ^ 2 := by
    simp only [negEnergy,b,ite_mul,zero_mul,div_mul_eq_mul_div,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_div]
  simp_rw [he]
  exact hu

theorem higher (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ i : Axis, ∀ p : ℕ,
      Within v g (fun _ w => (negEnergy (L := L) univ i w)^(p+1))
        ((8003*((L^3:ℕ):ℝ))^(p+1) * modeCost v C (p+1)) ∧
      ∀ R : ℝ, 0 < R → R ≤ L →
      Within v g (fun _ w => (negEnergy (low L R) i w)^(p+1))
        ((8002*((L^3:ℕ):ℝ)/R)^(p+1) * modeCost v C (p+1)) := by
  obtain ⟨C,hc,h⟩ := Mott.Tags.uniform_growth hv hg
  have hg' : 0 < g := by linarith
  refine ⟨C,hc,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL hl
  let : NeZero L := ⟨hl.ne'⟩
  intro i p
  refine ⟨moment hv hg' hc.le hL i univ p (by norm_num) (full_mass L),?_⟩
  intro R hr hu
  rw [mul_div_right_comm]
  exact moment hv hg' hc.le hL i (low L R) p (by positivity)
    (by rw [← mul_div_right_comm]; exact low_mass L hr hu)

end Sweep.Current
