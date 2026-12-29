module

public import Sweep.ParcelTiling

/-! # Comparison on the two tilings, before any limits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack
variable {κ C₀ S n h : ℕ} {Y : Weighted (Tip (Site L) p)}
  {U : Plan} {he : n ≤ l}

def levy (T : Plan) (ℓ : Layout H) (h C a k : ℕ) (θ : ℝ) (q : Tip (Site L) p) :=
  (cells ℓ L h).eval (fare q C a k (T.rad ℓ) θ)

theorem charges_tile (hl : l ≤ ℓ.d) (hh : h ≤ l) (he : n ≤ l) (q : Tip (Site L) p)
    (T : Plan) (C a k : ℕ) (θ : ℝ) :
    (unif (ℓ.Index l)).eval (fun i => charges T (ℓ.crop he i) h C a k θ q) =
      levy T ℓ h C a k θ q + levy T ℓ l C a k θ q := by
  unfold charges
  rw [Weighted.eval_add]
  exact congrArg₂ (· + ·) (nested hl hh he (fare q C a k (T.rad ℓ) θ))
    (by rw [levy,cells,Weighted.push_eval]; rfl)

theorem charges_top (q : Tip (Site L) p) (T : Plan) (ℓ : Layout H) (C a k l : ℕ) (θ : ℝ) :
    charges T ℓ l C a k θ q =
      levy T ℓ l C a k θ q + levy T ℓ ℓ.d C a k θ q := by
  unfold charges
  refine congrArg₂ (· + ·) rfl ?_
  rw [levy,cells,Weighted.push_eval]
  conv_lhs => rw [← (unif (ℓ.Index ℓ.d)).const_eval (unif_total _)
    (fare q C a k (T.rad ℓ) θ (ℓ.whole L))]
  refine (unif _).eval_congr fun i _ => ?_
  have hx := ℓ.root_mem ℓ.d i
  rw [Layout.nodes,Nat.sub_self,pow_zero,tiles_one,mem_singleton] at hx
  rw [Layout.area,hx]
  rfl

theorem combine (hl : l ≤ ℓ.d) (hh : h ≤ l) (he : n ≤ l) (q : Tip (Site L) p)
    (T U : Plan) (C a k : ℕ) (θ : ℝ) :
    dispersion ℓ h q ≤ 2 * (inner T ℓ he h C a k θ q + field U ℓ l C a k θ q +
      (levy T ℓ h C a k θ q + levy T ℓ l C a k θ q) +
      (levy U ℓ l C a k θ q + levy U ℓ ℓ.d C a k θ q)) := by
  simp only [inner,field_eq,Weighted.eval_sub,charges_tile hl hh he]
  rw [charges_top q U]
  exact (split_gap hl hh he q).trans_eq (by ring)

def tame (Y : Weighted (Tip (Site L) p)) (ℓ : Layout H) (h C a k R : ℕ) (θ x : ℝ) :=
  ∀ l, h ≤ l → l ≤ ℓ.d → ∀ i, Y.eval (fun q => fare q C a k R θ (ℓ.area L l i)) ≤ x

theorem tame.pay {x : ℝ} (ht : tame Y ℓ h C a k (T.rad ℓ) θ x)
    (hl : l ≤ ℓ.d) (hh : h ≤ l) :
    Y.eval (levy T ℓ l C a k θ) ≤ x := by
  unfold levy cells
  simp only [Weighted.push_eval]
  rw [Y.eval_swap]
  exact (unif _).eval_upper (unif_total _) fun i _ => ht l hh hl i

end Mott.Profile
