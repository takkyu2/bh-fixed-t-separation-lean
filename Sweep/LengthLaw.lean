module

public import Sweep.PDMatch
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Law of a cycle sampled by a uniform particle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

def part (C : Finset (Label L)) := (C.card:ℝ)/((L^3:ℕ):ℝ)

def evaluate (σ : Perm L) (φ : ℝ → ℝ) :=
  ∑ C ∈ cycles σ, part C * φ (part C)

def probe (v g : ℝ) (φ : ℝ → ℝ) (L : ℕ) := avg v g (fun σ : Perm L => evaluate σ φ)

def target (θ : ℝ) (φ : ℝ → ℝ) := (1-θ) * φ 0 + ∫ x in (0:ℝ)..θ, φ x

theorem part_unit (C : Finset (Label L)) : part C ∈ Set.Icc (0:ℝ) 1 := by
  have hh : C.card ≤ L^3 := (card_le_univ _).trans (Fintype.card_fin _).le
  unfold part
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast hh) (by positivity)⟩

theorem evaluate_const (σ : Perm L) [NeZero L] (a : ℝ) :
    evaluate σ (fun _ => a) = a := by
  have h : ∑ C ∈ cycles σ, part C = 1 := Mott.Marks.row_mass σ
  rw [evaluate,← sum_mul,h,one_mul]

theorem probe_add (v g : ℝ) (φ ψ : ℝ → ℝ) (L : ℕ) :
    probe v g (fun x => φ x + ψ x) L = probe v g φ L + probe v g ψ L := by
  simp only [probe,evaluate,mul_add,sum_add_distrib,avg_add]

theorem probe_mul (v g a : ℝ) (φ : ℝ → ℝ) (L : ℕ) :
    probe v g (fun x => a * φ x) L = a * probe v g φ L := by
  simp only [probe,evaluate,mul_left_comm (part _) a,← mul_sum,avg_scale]

theorem probe_mono (hv : 0 ≤ v) (hg : 0 ≤ g) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, φ x ≤ ψ x) (L : ℕ) :
    probe v g φ L ≤ probe v g ψ L :=
  avg_mono hv hg fun _ => sum_le_sum fun C _ =>
    mul_le_mul_of_nonneg_left (h _ (part_unit C)) (part_unit C).1

theorem power (hv : 0 ≤ v) (hg : 0 ≤ g) (hs : SuccessorLaw v g) (k : ℕ) :
    Tendsto (probe v g (fun x => x^k)) atTop (𝓝 (target (θminus v g) (fun x => x^k))) := by
  rw [target,integral_pow,zero_pow (Nat.succ_ne_zero k),sub_zero]
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,pow_one,Nat.cast_zero,zero_add,div_one,mul_one,sub_add_cancel]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with L hL
    have : NeZero L := ⟨hL.ne'⟩
    simp only [probe,evaluate_const,avg_const hv hg]
  have ht := mixed_limit hv hg hs (I := Unit) (d := fun _ => k+1) (fun _ => by omega)
  simp only [mixed,Fintype.prod_unique,Ewens.scaled_power _ _ _ (Nat.succ_pos k),
    (ranked_power _ (Nat.succ_pos k)).tsum_eq,integral_const_mul,power_mean (Nat.succ_pos k),
    Nat.cast_succ,mul_one_div] at ht
  rw [zero_pow hk,mul_zero,zero_add]
  unfold probe
  simpa only [evaluate,part,pow_succ'] using ht

end Length

end Sweep
