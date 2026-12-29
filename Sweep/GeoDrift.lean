module

public import Sweep.GeoZone
public import Sweep.Resample

/-! # A finite block with a contracting exponential moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Bits

theorem step_exp {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    Real.exp t ≤ 1 + 2*t := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t))
    (by positivity : 0 ≤ 1 + 2*t)
  nlinarith only [hh,mul_nonneg ht (sub_nonneg.mpr hu)]

def drift (n : ℕ) : ℝ := 1/(4*7^(n+1))
def toll (n : ℕ) : ℝ := drift n / (16*7^(n+1))

theorem drift_pos (n : ℕ) : 0 < drift n := by unfold drift; positivity
theorem drift_le (n : ℕ) : drift n ≤ 1/2 := by
  unfold drift
  exact one_div_le_one_div_of_le (by norm_num) (by
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := n+1)])

theorem toll_pos (n : ℕ) : 0 < toll n := by unfold toll drift; positivity

theorem toll_le (n : ℕ) : toll n ≤ drift n := by
  apply div_le_self (drift_pos n).le
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := n+1)]

theorem choose_radius : ∃ n : ℕ, initialCost * ratio^(n+1) ≤ 1/8 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt).const_mul initialCost
  rw [mul_zero] at h
  have ht := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨n,hn⟩ := eventually_atTop.1 ht
  exact ⟨n,(hn _ (show n ≤ n+1 by omega)).le⟩

variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

def penalty (n : ℕ) (t : Finset S × Finset S) :=
  Real.exp (2*toll n * t.1.card + drift n * t.2.card)

theorem penalty_le (hA : Network A) (x : S) (n : ℕ) (C : Finset (Finset S)) :
    penalty n (peek A x n C) ≤ 1 + drift n / 4 + (2*drift n) * (sphere A C x (n+1)).card := by
  have hz : ((zone A x n C).card : ℝ) ≤ 7^(n+1) := by
    exact_mod_cast (zone_bound hA x C n).trans
      (Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : n ≤ n+1))
  have hs : ((sphere A C x (n+1)).card : ℝ) ≤ 7^(n+1) := by
    exact_mod_cast sphere_bound hA x C (n+1)
  have hd := drift_pos n
  have ht := toll_pos n
  have h₁ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*toll n)
  have h₂ := mul_le_mul_of_nonneg_left hs hd.le
  rw [show 2*toll n * 7^(n+1) = drift n/8 by unfold toll; field_simp; ring] at h₁
  rw [show drift n * 7^(n+1) = 1/4 by unfold drift; field_simp] at h₂
  unfold penalty peek
  dsimp only
  refine (step_exp (by positivity) (by linarith only [h₁,h₂,drift_le n])).trans ?_
  linarith only [h₁]

theorem one_step [AddCommGroup S] (F : Frame A) (x : S)
    (hn : initialCost * ratio^(n+1) ≤ 1/8) :
    avg coin univ (fun C => penalty n (peek A x n C)) ≤ Real.exp (drift n) := by
  refine le_trans (avg_le coin_valid (fun C _ => penalty_le F.network x n C)) ?_
  rw [avg_add,avg_const,avg_left]
  have hs := (sphere_decay F x (n+1)).trans hn
  have hd := drift_pos n
  linarith only [mul_le_mul_of_nonneg_left hs hd.le,hd,Real.add_one_le_exp (drift n)]

end Sweep.Geo
