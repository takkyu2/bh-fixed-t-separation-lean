module

public import Sweep.SlideCharge
public import Sweep.ChargeWall

/-! # A strictly positive lower bound on the charge variance per site at finite inverse temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

def compression (m : ℕ) (β : ℝ) :=
  Real.exp (-β) / (2 * (9 * ((m+1:ℕ):ℝ)))

theorem compression_pos (m : ℕ) (β : ℝ) : 0 < compression m β := by
  unfold compression; positivity

theorem Dilute.grand_spread (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) (a : ℝ) :
    let F := catalog G K n m
    Fintype.card S * compression m (elapsed n m t) ≤
      F.localMean (closedW B h t) univ (fun A => ((charge excess A:ℝ)-a)^2) := by
  let F := catalog G K n m
  let k : Fin (K+1) := ⟨0,by omega⟩
  have hk : k.val ≠ 1 := by simp [k]
  let D := defects (S := S) n m k
  have hh' : |h| ≤ 3/8 := by linarith
  have hc := defects_candidates (n := n) H.hood H.diag hh' H.step hk
  have hq (p) (hp : p ∈ D) : excess p = -1 := by rw [defect_charge hp]; simp [k]
  have he : atom h k.val + 1/32 ≤ 1 := by
    simp [atom,k]; linarith [(abs_le.mp hh).2]
  have ha := H.mean_defects hk hh'
  have hb : 0 ≤ elapsed n m t := by linarith [H.beta]
  have hz : Fintype.card S * Real.exp (-elapsed n m t) ≤
      F.mean (closedW B h t) (Catalogue.mark D) univ :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left he hb])) (Nat.cast_nonneg _)).trans ha
  have hs := F.slides (H.nonneg h) hc hq le_rfl
  have hd : 0 < 9 * ((m+1:ℕ):ℝ) := by positivity
  have ht := hs.charge_spread hd a
  rw [F.law_eval,F.law_eval] at ht
  dsimp only
  rw [compression,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine hz.trans ?_
  unfold mean localMean
  rw [mul_comm (_ / _),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (F.partition_pos (H.nonneg _) _).le

end Mott

