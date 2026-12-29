module

public import Sweep.GreenCurrent

/-! # Expected negative-Sobolev energy and its low-frequency bound for every repulsion -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


omit [NeZero L] in
theorem norm_square (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]

theorem component_moment (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (k : Site L) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
      mass v g a * ‖component i k a.2.2‖ ^ 2) m ∧ m ≤ 2 * v * ((L^3:ℕ):ℝ) := by
  obtain ⟨u,hu,bu⟩ := signal hv hg i (fun x => (wave x k).re)
  obtain ⟨t,ht,bt⟩ := signal hv hg i (fun x => (wave x k).im)
  refine ⟨u+t,?_,(add_le_add bu bt).trans_eq ?_⟩
  · simp only [norm_square,real_component,imag_component,mul_add,sum_add_distrib]
    exact hu.add ht
  rw [← mul_add,← sum_add_distrib]
  simp only [← norm_square,norm_wave,one_pow,sum_const,card_univ,Mott.site_card,
    nsmul_eq_mul,mul_one]

def negEnergy (s : Finset (Site L)) (i : Axis) (w : Word L n) :=
  (∑ k ∈ s, green k * ‖component i k w‖ ^ 2) / ((L^3:ℕ):ℝ)

theorem energy_estimate (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (s : Finset (Site L)) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
      mass v g a * negEnergy s i a.2.2) m ∧ m ≤ 2 * v * ∑ k ∈ s, green k := by
  choose M hM bM using component_moment (L := L) hv hg i
  have hh := (hasSum_sum (s := s) (fun k _ => (hM k).mul_left (green k))).div_const
    (((L^3:ℕ):ℝ))
  refine ⟨(∑ k ∈ s, green k * M k) / ((L^3:ℕ):ℝ),?_,?_⟩
  · apply hh.congr_fun
    intro n
    simp only [negEnergy,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
    exact congrArg (· / _) (sum_congr rfl fun k _ => sum_congr rfl fun a _ =>
      mul_left_comm _ _ _)
  · rw [sum_div,mul_sum]
    refine sum_le_sum fun k _ => ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bM k) (green_pos k).le)
      (by positivity)).trans_eq ?_
    have := side_pos L
    field_simp

theorem low_energy (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (hr : 0 < R) (hl : R ≤ L) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n,
      mass v g a * negEnergy (low L R) i a.2.2) m ∧ m ≤ 16004 * v * ((L^3:ℕ):ℝ) / R := by
  obtain ⟨m,hs,hb⟩ := energy_estimate hv hg i (low L R)
  exact ⟨m,hs,hb.trans ((mul_le_mul_of_nonneg_left (low_mass L hr hl)
    (mul_nonneg zero_le_two hv)).trans_eq (by ring))⟩

end Sweep.Current
