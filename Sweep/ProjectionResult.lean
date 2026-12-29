module

public import Sweep.ProjectionPoints

/-! # Sublinear conditional increments on a prescribed mesoscopic ball -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}


omit [DecidableEq τ] in
theorem conditional_distance (h : Panel (P.root n) (record hd) G W)
    (hg : (P.root n).event (fun x => ¬G x) ≤ ε)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, (P.root n).eval (fun x => |north F i x|) ≤ c)
    (ht : ∀ i, (P.root n).eval (fun x => |north F i x - keepSlope B F i x|) ≤ δ)
    (hB : 0 ≤ B) (hd' : 0 ≤ δ)
    (h₂ : width D ≤ L) (hk : k ≤ D) (hs : j + R + 3*blockSize q ≤ D)
    (hQ : cubeReady m k q L w B δ) (hε : 2*B*ε ≤ δ)
    (he : P.points B F D - P.points B F k ≤ δ^2) (hu : separation 0 u ≤ j) :
    W.variation (P.imageValue G hd F) u 0 ≤ j*(5*δ) + 6*blockSize q*c := by
  have hq : 0 < q := (by decide : 0 < 5).trans_le hQ.1
  have hb : blockSize q ≤ L := (Nat.pow_le_pow_right hq
    (by decide : 60000 ≤ 100000)).trans hQ.2.2.2.2.1
  let : NeZero (blockSize q) := ⟨by unfold blockSize; positivity⟩
  refine (P.end_pair h (block (blockSize q) F)).trans (add_le_add
    (P.distance_image (by positivity) ((sep_symm _ _).trans_le hu) ?_) ?_)
  · intro x i hx
    rw [← funext (fun z => north_block F (blockSize q) z i)]
    have h₁ := (width_le hk).trans h₂
    exact P.projected_mean h hg (P.north_mean F i) (ht i) hB
      (fun z _ => keepSlope_bound F hB i z) hk (by omega) hd'
      ((P.points_step B F h₁ h₂ hk i).trans he) hQ hε
  exact (mul_le_mul_of_nonneg_left (P.end_cost hc hf hb) zero_le_two).trans_eq (by ring)

end Mott.Scene.Trial
