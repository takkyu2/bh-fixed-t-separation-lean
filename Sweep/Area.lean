module

public import Sweep.Homogeneous
public import Winding.UniformBox

/-! # At least thirty-one thirty-seconds of the expected mass lies above the area cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

def tail (L : ℕ) (r β : ℝ) (k : ℕ) := ∑ σ, prob L r β σ * mass k σ

theorem mesh_tail (hL : 0 < L) (M k : ℕ) (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    Tendsto (fun n => traceMass (cubicMesh L M n r h w) k / symTrace (cubicMesh L M n r h w))
      atTop (𝓝 (tail L r (M * w) k)) := by
  have htr : Continuous (fun A : LabelKernel (Site L) (L^3) => traceMass A k) :=
    (continuous_finsetSum _ fun σ _ => (continuous_inserted σ).mul continuous_const).div_const _
  have he : tail L r (M*w) k = traceMass (labelledThermal L r (M*w)) k / Z L r (M*w) := by
    simp only [tail,prob,traceMass,div_div,sum_div,div_mul_eq_mul_div]
  rw [he]
  exact (htr.continuousAt.tendsto.comp (cubicMesh_limit hL M r h w)).div
    (mesh_partition hL M r h w) (Z_pos L hr (by positivity)).ne'

theorem adjust (L m n : ℕ) (r h w : ℝ) :
    slice (L^3) h (cubicRates L r) (w / ((n+1:ℕ):ℝ)) ^ ((n+1)*(m+1)) =
      cubicMesh L (m+1) (n+1) r 0 w := by
  have he : slice (L^3) h (cubicRates L r) (w / ((n+1:ℕ):ℝ)) =
      slice (L^3) 0 (cubicRates L r) (w / ((n+1:ℕ):ℝ)) := by
    ext x y
    rw [slice_apply,slice_apply,diagonalEnergy_unit_filling,diagonalEnergy_unit_filling]
  rw [he, pow_mul]
  rfl

variable [NeZero L]
set_option exponentiation.threshold 4096
theorem panel_area (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (B : Panel ℓ N M C S ε (Wind.price L) P.law)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ traceMass (cubicMesh L (m+1) (n+1) r 0 w) (L^2) /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) := by
  have hl : 2^(z^70) ≤ L :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right hc.pos (by decide))).trans hc.low
  have hl' : L^2 * 2^(z^70) ≤ L^3 := by
    simpa only [pow_succ L 2] using Nat.mul_le_mul_left (L^2) hl
  have hrush : rush ℓ N M (L^2) / ℓ.space ≤ 1/(z:ℝ)^60 :=
    (hc.cuts e).paid (pow_pos (NeZero.pos L) _) hl'
  have hsc := (B.scarce (Nat.zero_le _) (L^2)).trans
    ((add_le_add_right hrush _).trans (hc.scarce e))
  have ha := mass_scarcity P ℓ (L^2)
  rw [adjust] at ha
  exact le_trans (by linarith only [hsc]) ha

set_option maxHeartbeats 800000 in
theorem area_lower [NeZero (3*H)] (T : Timing s r q V Q b d m w)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ tail L r (beta s r) (L^2) := by
  rw [T.mesh.length]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (mesh_tail (by omega) (m+1) (L^2) r 0 w T.mesh.pos.le (by linarith only [T.mesh.lower])) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1)] with n hn hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform T.mesh hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  exact panel_area P (Panel.actual P le_rfl hP hp T hK hL hn (by omega)
    garden hz ho he hs hb) hc e

end Mott.Marked
