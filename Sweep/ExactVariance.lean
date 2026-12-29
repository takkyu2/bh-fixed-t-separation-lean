module

public import Sweep.MeshVariance

/-! # Removal of the time mesh for the two-cycle factorial moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


variable [NeZero L]

def offExact (r β : ℝ) (k L : ℕ) := offShare (labelledThermal L r β) k

omit [NeZero L] in
theorem off_limit (hL : 0 < L) (hr : 0 ≤ r) (hw : 0 ≤ w) (m k : ℕ) :
    Tendsto (fun n => offShare (cubicMesh L (m+1) (n+1) r 0 w) k)
      atTop (𝓝 (offExact r ((m+1:ℕ)*w) k L)) := by
  have hc : Continuous (fun W : LabelKernel (Site L) (L^3) => offDiag W k) :=
    (continuous_finsetSum _ fun σ _ => (continuous_inserted σ).mul continuous_const).div_const _
  have ht := hc.continuousAt.tendsto.comp (cubicMesh_limit hL (m+1) r 0 w)
  have hu := (ht.div (mesh_partition hL (m+1) r 0 w)
    (Z_pos L hr (by positivity)).ne').div_const (((L^3:ℕ):ℝ)^2)
  unfold offExact offShare symTrace
  rw [partition_trace]
  exact hu.comp (tendsto_add_atTop_nat 1)

theorem exact_variance (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w)
    (hb : β = ((m+1:ℕ):ℝ)*w) (hl : width (2*R+1) ≤ L) (hd : d ≤ R)
    (hk : k+1+(k+1) ≤ L^3) (hs : sized L m β ε) (he : Real.exp (-(R:ℝ)) ≤ ε) :
    offExact r β (k+1) L - exactShare r β (k+1) L ^ 2 ≤
      totalError L m d R (k+1) r β ε := by
  have hL : 3 ≤ L := by unfold width at hl; omega
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hw' : 0 ≤ w := by linarith
  have hu := off_limit (L := L) (by omega) hr hw' m (k+1)
  have hv := share_limit (L := L) (by omega) hr hw' m (k+1)
  rw [← hb] at hu hv
  refine le_of_tendsto (hu.sub (hv.pow 2)) (Eventually.of_forall fun n => ?_)
  have htime : elapsed n m (w / (n+1:ℕ)) = β := by rw [elapsed_eq,hb]
  rw [← htime] at hs ⊢
  exact mesh_variance (cubic_dilute_of_rate hL hr ha hw) hr hl hd hk hK le_rfl hs he rfl

end Mott.Tags

