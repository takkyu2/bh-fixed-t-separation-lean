module

public import Sweep.TagTwoBoxes

/-! # Removing the mesh before either of the two volumes is taken to infinity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch
variable {R L k n m d K : ℕ} [NeZero L] {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site (width R)) k}

open Catalogue
variable {h' ε : ℝ}

variable {P : ℕ}

def exactShare (r β : ℝ) (k L : ℕ) := share (labelledThermal L r β) k

omit [NeZero L] in
theorem share_limit (hL : 0 < L) (hr : 0 ≤ r) (hw : 0 ≤ w) (m k : ℕ) :
    Tendsto (fun n => share (cubicMesh L (m+1) (n+1) r 0 w) k)
      atTop (𝓝 (exactShare r ((m+1:ℕ)*w) k L)) := by
  have hc : Continuous (fun W : LabelKernel (Site L) (L^3) => observable W k) :=
    (continuous_finsetSum _ fun σ _ => (continuous_inserted σ).mul continuous_const).div_const _
  have ht := hc.continuousAt.tendsto.comp (cubicMesh_limit hL (m+1) r 0 w)
  have hu := (ht.div (mesh_partition hL (m+1) r 0 w)
    (Z_pos L hr (by positivity)).ne').div_const ((L^3:ℕ):ℝ)
  unfold exactShare share symTrace
  rw [partition_trace]
  exact hu.comp (tendsto_add_atTop_nat 1)

theorem exact_gap (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w) (hb : β = ((m+1:ℕ):ℝ)*w)
    (hl : width R ≤ L) (hp : width R ≤ P) (hd : d ≤ R)
    (hlk : k+1 ≤ L^3) (hpk : k+1 ≤ P^3)
    (hs : sized L m β ε) (hs' : sized P m β ε)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hc : tiltFactor m β * Real.exp (-(R:ℝ)) ≤ ε) :
    |exactShare r β (k+1) L - exactShare r β (k+1) P| ≤ 2 * budget (k+1) m d r β ε := by
  have hL : 3 ≤ L := by unfold width at hl; omega
  have hP : 3 ≤ P := by unfold width at hp; omega
  let K := max (L^3) (P^3)
  have hlK : L^3 ≤ K := le_max_left _ _
  have hpK : P^3 ≤ K := le_max_right _ _
  have hK : 2 ≤ K := le_trans (by norm_num : 2 ≤ (3:ℕ)^3) ((Nat.pow_le_pow_left hL _).trans hlK)
  let : NeZero K := ⟨by omega⟩
  let : NeZero P := ⟨by omega⟩
  have hw' : 0 ≤ w := by linarith
  have hu := share_limit (L := L) (by omega) hr hw' m (k+1)
  have hv := share_limit (L := P) (by omega) hr hw' m (k+1)
  rw [← hb] at hu hv
  refine le_of_tendsto (hu.sub hv).abs (Eventually.of_forall fun n => ?_)
  have htime : elapsed n m (w / (n+1:ℕ)) = β := by rw [elapsed_eq,hb]
  rw [← htime] at hs hs' hc ⊢
  exact mesh_gap (cubic_dilute_of_rate hL hr ha hw) (cubic_dilute_of_rate hP hr ha hw)
    hr hl hp hd hlk hpk hK hlK hpK hs hs' he hc rfl

end Mott.Tags

