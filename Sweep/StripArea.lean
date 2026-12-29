module

public import Sweep.Area
public import Sweep.StripScarce

/-! # Transfer to the labeled thermal expectation for an arbitrary total period -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096
theorem strip_area (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hw : 2048*ℓ.B ≤ H)
    (B : StripPanel ℓ N M C S ε (Wind.price L) P.law)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ traceMass (cubicMesh L (m+1) (n+1) r 0 w) (L^2) /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) := by
  have hl : 2^(z^70) ≤ L :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right hc.pos (by decide))).trans hc.low
  have hl' : L^2 * 2^(z^70) ≤ L^3 := by
    simpa only [pow_succ L 2] using Nat.mul_le_mul_left (L^2) hl
  have hrush : rush ℓ N M (L^2) / ℓ.space ≤ 1/(z:ℝ)^60 :=
    (hc.cuts e).paid (pow_pos (NeZero.pos L) _) hl'
  have hsc := (B.scarce hw (Nat.zero_le _) (L^2)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hrush (by norm_num : (0:ℝ) ≤ 2)) _)
  have ha := mass_scarcity P ℓ (L^2)
  rw [adjust] at ha
  have hr := hc.risk_zero e
  change ℓ.risk 0 (Wind.price L) (ε^15) ≤ _ at hr
  exact le_trans (by linarith only [hr,hsc,e.tiny,hc.negligible (by decide : 1 ≤ 60)]) ha

set_option maxHeartbeats 800000 in
theorem strip_lower [NeZero (3*H)] {s' : ℝ} {l₀ : ℕ}
    (T : Timing s r q V Q b d l₀ w) (hsub : l₀ ≤ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) (hw : 2048*ℓ.B ≤ H)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ tail L r (beta s' r) (L^2) := by
  rw [hm'.length]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (mesh_tail (by omega) (m+1) (L^2) r 0 w T.mesh.pos.le (by linarith only [T.mesh.lower])) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1)] with n hn hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  exact strip_area P hw (StripPanel.actual P le_rfl hP hp T hsub hK hL hn (by omega)
    garden hz ho hext hrows hh he hs hb) hc e

end Mott.Marked
