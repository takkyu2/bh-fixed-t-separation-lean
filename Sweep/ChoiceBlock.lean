module

public import Sweep.ChoicePrice

/-! # Spatial mixing for signed functions of an unrestricted observation alphabet -/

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

open Patch Spatial.Bands
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}


omit [DecidableEq τ] in
theorem block_scale (hd : width R ≤ L) (hb : ∀ z, |f z| ≤ B)
    (q : ℕ) [NeZero q] (c : ℝ) (x : Root τ L K n m d) :
    block q (fun y => f (record hd y)) x - (2*B*c-B) =
      2*B * block q (fun y => scaled B (f (record hd y))-c) x := by
  unfold block Spatial.smooth
  rw [← (unif (Site q)).const_eval (unif_total _) (2*B*c-B),← Weighted.eval_sub,
    ← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun u _ => ?_
  linarith only [scaled_eq (hb (record hd ((x.1 + Spatial.offset L u),x.2)))]

omit [DecidableEq τ] in
theorem mix_block (hd : width R ≤ L) (hq : 5 ≤ q) (hm : m+1 ≤ q) (hj : R ≤ q^6006)
    (hc : reserveCost m (((m+1:ℕ):ℝ)*w) ≤ q) (hL : q^100000 ≤ L)
    (hB : 0 ≤ B) (hf : ∀ z, |f z| ≤ B) :
    (P.root n).eval (fun x => |block (blockSize q) (fun y => f (record hd y)) x|) ≤
      |(P.root n).eval (fun x => f (record hd x))| + 4*B/q := by
  have hq' : 0 < q := by omega
  let : NeZero (blockSize q) := ⟨by unfold blockSize; positivity⟩
  obtain ⟨c,he⟩ := mix_origin P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two
    P.side P.capacity P.mesh hd P.domain hq hm hj hc hL
    (fun z => scaled_unit B (f z))
  have hh := Weighted.tiny_mean (P.normal n) hq' he
  refine (Weighted.signed_fluctuation (P.normal n) (2*B*c-B)).trans ?_
  rw [P.block_mean]
  apply add_le_add le_rfl
  simp only [block_scale hd hf _ c,abs_mul,abs_of_nonneg (show 0 ≤ 2*B by positivity),
    Weighted.eval_mul]
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 2*B by positivity)) zero_le_two).trans_eq (by ring)

end Mott.Scene.Trial
