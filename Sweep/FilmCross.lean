module

public import Sweep.FilmLocal

/-! # A comparison estimate permitting unrelated pin densities on the two boxes -/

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

open Patch
variable {R : ℕ} (hd : width R ≤ L)


variable {a M : ℕ} [NeZero M] {ρ' : ℝ}
set_option exponentiation.threshold 200000

include U in
theorem eval_cross (hp' : 0 < ρ') (hu' : ρ' ≤ 1/2) (hM : 3 ≤ M) (hs' : M^3 ≤ K)
    {F : Field τ K n m d} (h : ReadsAt R F) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ (L : ℕ) [NeZero L] (_hl : width R ≤ L) (x : Root τ L K n m d), |F L x| ≤ b)
    (hv : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol L))
    (hv' : largeEnough m (((m+1:ℕ):ℝ) * w) (rootVol M))
    (ha : 5 ≤ a) (ht : m+1 ≤ a) (hd' : R ≤ a^6006)
    (hc : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ a) (h₁ : margin m (((m+1:ℕ):ℝ)*w) ≤ a)
    (h₂ : a^100000 ≤ L) (h₃ : a^100000 ≤ M) :
    |(rooted hr hw hp hu cal hk hl hs n).eval (F L) -
      (rooted hr hw hp' hu' cal hk hM hs' n).eval (F M)| * (a:ℝ)^1000 ≤ 8*b := by
  have hl' := (margin_width ha hd' h₂).1
  have hm' := (margin_width ha hd' h₃).1
  rw [eval_local hr hw hp hu cal hk hl hs U hl' h,eval_local hr hw hp' hu' cal hk hM hs' U hm' h]
  exact listen_signed U hv hv' hr hw hl' hm' hk cal ha ht hd' hc h₁ h₂ h₃ hb (decoder_le hb hf)

end Mott.Scene
