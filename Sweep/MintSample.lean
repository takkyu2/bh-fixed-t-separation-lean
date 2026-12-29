module

public import Sweep.MintBound
public import Sweep.BeadResidue

/-! # The retained label fraction and the weighted arc energy on the canonical marked scene -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

variable [DecidableEq τ]
open Spray Sweep.Chain

variable {q : ℝ} {V Q b l₀ κ : ℕ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
open Weighted


def stake (a : Scene τ L K n m d) :=
  flow (Bead.label (rowLabel a.book)) (active a)

def premium (t : ℝ) (a : Scene τ L K n m d) :=
  |stake a - t|

def arcScore (i : Axis) (a : Scene τ L K n m d) :=
  arcPower (route a) (Spray.marks a.pin) (a.book.floorStep i)

def gain (i : Axis) (e : ℕ) (a : Scene τ L K n m d) :=
  stake a ^ e * (Lace.excess e * arcScore i a)

theorem stake_unit (a : Scene τ L K n m d) : stake a ∈ Set.Icc (0:ℝ) 1 :=
  Lace.flow_unit (Bead.label_pos _) (Bead.mass_le _) _

theorem premium_unit {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : Scene τ L K n m d) :
    premium t a ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h₁,h₂⟩ := stake_unit a
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [ht.2,h₁],by linarith only [ht.1,h₂]⟩⟩

theorem arcScore_nn (i : Axis) (a : Scene τ L K n m d) : 0 ≤ arcScore i a :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gain_zero (i : Axis) (a : Scene τ L K n m d) : gain i 0 a = arcScore i a/2 := by
  norm_num [gain,Lace.excess,Lace.base]
  ring

include hl in
theorem board_premium (B : Book τ L K n m (L^3) d) (π : Reel (L^3) n m)
    (c : Toss B.Mark × Toss (activeFilm B)) (t : ℝ) :
    (L:ℝ)^3 * |flow (Bead.label (rowLabel B)) (kept (smallCircuit B π) c) - t| =
      Bead.error ((smallCircuit B π).run c.1) (rowLabel B) t (Spray.marks c.2) := by
  have hL : 0 < L := by omega
  rw [Bead.section_mass,Bead.error,Bead.included,Nat.cast_pow]
  conv_lhs => lhs; rw [← abs_of_pos (by positivity : 0 < (L:ℝ)^3)]
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem signed_eq (i : Axis) (t β : ℝ) (e : ℕ) :
    let μ := law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs n
    (L:ℝ)^3 * μ.eval (premium t) + β * μ.eval (gain i e) =
      MeshLaw.beadEnergy T E L K n ρ i t β e := by
  dsimp only
  rw [MeshLaw.beadEnergy,dite_eq_left ⟨hs,hk,hl,hw,hp,hu⟩,← eval_mul,← eval_mul,← eval_add]
  refine (sample_law T.mesh.pos.le hw hp hu (E.book T.blocks.calendar) hk hl hs (n:=n)
    (fun B π c => (L:ℝ)^3 * |flow (Bead.label (rowLabel B)) (kept (smallCircuit B π) c) - t| +
      β * Lace.leading ((smallCircuit B π).run c.1) (Spray.marks c.2)
        (Bead.label (rowLabel B)) (B.floorStep i) e)).trans ?_
  unfold MeshLaw.beadMesh
  refine eval_congr _ fun z _ => ?_
  split
  · unfold onFilm Book.beadFilm
    refine eval_congr _ fun π _ => ?_
    simp only [board_premium hl,eval_add,eval_mul]
    rfl
  rfl

end Mott.Scene
