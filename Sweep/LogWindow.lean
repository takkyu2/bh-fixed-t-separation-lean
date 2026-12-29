module

public import Sweep.LogTail
public import Sweep.LogPairs
public import Sweep.CommonMass

/-! # A finite-volume bound shared by all couplings in the strong exchange interval -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem room_log {A : ℕ} (hL : 4*A ≤ L) (h : 3 ≤ L) :
    2*(A*(Nat.log 2 L + 1)) ≤ L^3 := by
  have hu : Nat.log 2 L + 1 ≤ 2*L := by have := Nat.log_le_self 2 L; omega
  calc
    _ ≤ 2*(A*(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
    _ = 4*A*L := by ring
    _ ≤ L*L := Nat.mul_le_mul_right L hL
    _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)

theorem log_window :
    ∃ (σ G v₀ : ℝ) (A : ℕ), 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < A ∧
      (∀ v ≥ v₀, 2*G ≤ 2*v/σ) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ),
        let d := A * (Nat.log 2 L + 1)
        31/32 ≤ tail v g (L^3 / d) L ∧ 31 / (64 * (d:ℝ)) ≤ P₂ v g L := by
  obtain ⟨S,R,A,hS,hR,hA,he⟩ := Mott.Marked.log_tail
  let D := max G R⁻¹
  let v₀ := max (2^45) (S * D)
  have hd : G ≤ D := le_max_left _ _
  have hs : 0 < S := by linarith
  refine ⟨S,D,v₀,A,hS,G_one.trans hd,le_max_left _ _,hA,?_,?_⟩
  · intro v hv
    rw [le_div_iff₀ hs]
    linarith only [(show S * D ≤ v from (le_max_right _ _).trans hv)]
  filter_upwards [he,eventually_ge_atTop 3,eventually_ge_atTop (4*A)] with L hL hl hvol
  intro v hv g hg d
  have hp := G_pos.trans_le (hd.trans hg.1)
  have hr : g⁻¹ ≤ R := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hR)
      (show R⁻¹ ≤ g from (le_max_right _ _).trans hg.1)
  have ht : S ≤ 2*v/g :=
    (le_div_iff₀ hp).mpr (by linarith only [(le_div_iff₀ hs).mp hg.2])
  have hd' : 0 < d := Nat.mul_pos hA (Nat.succ_pos _)
  have hd'' : 2*d ≤ L^3 := room_log hvol hl
  have hk : 2 ≤ L^3/d := (Nat.le_div_iff_mul_le hd').mpr hd''
  have hc : 31/32 ≤ tail v g (L^3/d) L := by
    rw [tail_eq v hp,← exchange_time v hp]
    exact hL _ ht _ (inv_pos.mpr hp) hr _ (by omega) (Nat.div_mul_le_self _ _)
  exact ⟨hc,log_pair_estimate ((show (0:ℝ) ≤ 2^45 by norm_num).trans
    ((le_max_left _ _).trans hv)) hp.le hl hd' hd'' hc⟩

end Sweep

