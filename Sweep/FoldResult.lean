module

public import Sweep.FoldScale

/-! # Both mesoscopic energies approximate twice the physical individual winding per side -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


namespace FilmEnergy

open Mott (Weeks Timing)
open Mott.Wind.Resolvent

def markRate (L : ℕ) := Window.coarse L (marks L)

def powerError (L : ℕ) := ((L:ℝ)^(1/4800:ℝ))⁻¹

theorem powerError_zero : Tendsto powerError atTop (𝓝 0) :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4800) |>.comp
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem mesoscopic :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        ∃ y q w : ℝ, ∃ V Q b d l₀ κ m : ℕ,
        ∃ T : Timing y g⁻¹ q V Q b d l₀ w, ∃ E : Weeks κ l₀ m,
        ((m+1:ℕ):ℝ)*w = v*g ∧ ∀ᶠ L : ℕ in atTop, ∀ i e, ∀ᶠ n in atTop,
          |2*(I v g i L/L) - Mott.MeshLaw.energy T E L n (markRate L) i e / (L:ℝ)^3| ≤
            powerError L := by
  obtain ⟨s,δ,hs,hd,ht⟩ := Mott.Profile.fold_wedge
  refine ⟨s,max (10^19) (max Sweep.G δ⁻¹),hs,le_max_left _ _,?_⟩
  intro v _ g hG hS
  obtain ⟨hg,hG⟩ := max_le_iff.mp hG
  obtain ⟨hg₀,hd'⟩ := max_le_iff.mp hG
  have hg' : 0 < g := by linarith
  have hv' : 1 ≤ v := by
    have h₀ := (le_div_iff₀ hg').mp (hs.trans hS)
    linarith
  obtain ⟨y,q,w,V,Q,b,d,l₀,κ,m,T,E,hw,a,ha⟩ := ht _ hS _ (inv_pos.mpr hg')
    ((inv_le_comm₀ hg' hd).mpr hd') v g hv' hg rfl (exchange_time v hg') hg₀ (hs.trans hS)
  refine ⟨y,q,w,V,Q,b,d,l₀,κ,m,T,E,hw,?_⟩
  filter_upwards [ha,mark_growth a,eventually_ge_atTop 2] with L hl hu hL
  intro i e
  filter_upwards [hl _ hu.1 (marks_side _) _ le_rfl i (some e)] with n hn
  have h₀ : 0 < L := by omega
  have h₁ : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hL
  have h₂ : 0 < marks L := lt_of_lt_of_le (pow_pos (by omega) _) hu.1
  unfold powerError
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr h₂ : (0:ℝ) < marks L)
  exact hn.trans ((le_inv_mul_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hu.2))

end FilmEnergy

end Sweep
