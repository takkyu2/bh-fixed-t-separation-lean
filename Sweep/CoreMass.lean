module

public import Sweep.CoreTail
public import Sweep.LogWindow

/-! # Nearly full cycle occupation for any prescribed tolerance -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem high_tail {η : ℝ} (hη : 0 < η) :
    ∃ (S D : ℝ) (A : ℕ), 2048 ≤ S ∧ 10^19 ≤ D ∧ 0 < A ∧
      (∀ᶠ L : ℕ in atTop, ∀ v > (0:ℝ), ∀ g ≥ D, S ≤ 2*v/g →
        1-η ≤ tail v g (L^3/(A*(Nat.log 2 L+1))) L) ∧
      ∀ v > (0:ℝ), ∀ g ≥ D, S ≤ 2*v/g → 1-η ≤ θminus v g := by
  obtain ⟨S,R,A,hS,hR,hA,he⟩ := Mott.Marked.precise_tail hη
  let D := max (10^19:ℝ) R⁻¹
  have hd : 10^19 ≤ D := le_max_left _ _
  have h : ∀ᶠ L : ℕ in atTop, ∀ v > (0:ℝ), ∀ g ≥ D, S ≤ 2*v/g →
      1-η ≤ tail v g (L^3/(A*(Nat.log 2 L+1))) L := by
    filter_upwards [he,eventually_ge_atTop 3,eventually_ge_atTop (4*A)] with L hL hl hv
    intro v _ g hg ht
    have hp : 0 < g := lt_of_lt_of_le (by norm_num) (hd.trans hg)
    have hr : g⁻¹ ≤ R := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR)
        (show R⁻¹ ≤ g from (le_max_right _ _).trans hg)
    have hk := (Nat.le_div_iff_mul_le (Nat.mul_pos hA (Nat.succ_pos _))).mpr (room_log hv hl)
    rw [tail_eq v hp,← exchange_time v hp]
    exact hL _ ht _ (inv_pos.mpr hp) hr _ (lt_of_lt_of_le (by decide : 0 < 2) hk) (Nat.div_mul_le_self _ _)
  refine ⟨S,D,A,hS,hd,hA,h,?_⟩
  intro v hv g hg ht
  have hg' : 0 ≤ g := le_trans (by norm_num) (hd.trans hg)
  refine le_ciInf fun k => le_liminf_of_le (tail_upper hv.le hg' k).isCoboundedUnder_ge ?_
  filter_upwards [h,eventually_ge_atTop (4*(k*A)),eventually_ge_atTop 3] with L hL h₁ h₂
  refine (hL v hv g hg ht).trans (tail_anti hv.le hg' L ?_)
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hA (Nat.succ_pos _))).mpr
  rw [← mul_assoc]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (room_log h₁ h₂)

end Sweep
