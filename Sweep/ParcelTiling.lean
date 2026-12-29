module

public import Sweep.ParcelPanel

/-! # Combining two successive comparisons by an exact identity for subcells -/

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

def cells (ℓ : Layout H) (L l : ℕ) [NeZero L] := (unif (ℓ.Index l)).push (ℓ.area L l)

theorem cells_total (ℓ : Layout H) (L l : ℕ) [NeZero L] : (cells ℓ L l).total = 1 :=
  ((unif _).push_total _).trans (unif_total _)

theorem nested (hl : l ≤ ℓ.d) (hh : h ≤ l) (he : n ≤ l) (f : Weighted (Site L) → ℝ) :
    (unif (ℓ.Index l)).eval (fun i => (cells (ℓ.crop he i) L h).eval f) = (cells ℓ L h).eval f := by
  let g (X : Point) := f (boxLaw L (ℓ.sideAt h) X)
  have h₁ (i : ℓ.Index l) : (cells (ℓ.crop he i) L h).eval f =
      (∑ x ∈ tiles (ℓ.b^(l-h)) (ℓ.root l i), g x)/((ℓ.b^(l-h):ℕ):ℝ)^3 := by
    rw [cells,Weighted.push_eval]
    change (unif ((ℓ.crop he i).Index h)).eval
      (fun j => g ((ℓ.crop he i).root h j)) = _
    rw [← Weighted.push_eval]
    exact Layout.group_eval (ℓ.crop he i) h g
  simp_rw [h₁]
  have hd : ℓ.b^(ℓ.d-h) = ℓ.b^(l-h) * ℓ.b^(ℓ.d-l) := by rw [← pow_add]; congr 1; omega
  let t := fun x => ∑ y ∈ tiles (ℓ.b^(l-h)) x, g y
  have h₂ : (cells ℓ L h).eval f = (ℓ.group h).eval g := by
    rw [cells,Layout.group,Weighted.push_eval,Weighted.push_eval]; rfl
  rw [Weighted.eval_div,h₂]
  change (unif _).eval (fun i => t (ℓ.root l i)) / _ = _
  rw [← Weighted.push_eval]
  change (ℓ.group l).eval t / _ = _
  rw [Layout.group_eval,Layout.group_eval,Layout.nodes,Layout.nodes,hd,
    sum_tiles_mul (pow_pos ℓ.base_pos _) (pow_pos ℓ.base_pos _),Nat.cast_mul,mul_pow,
    div_div,mul_comm (((ℓ.b^(ℓ.d-l):ℕ):ℝ)^3)]

def dispersion (ℓ : Layout H) (h : ℕ) (q : Tip (Site L) p) :=
  (cells ℓ L h).eval (fun A => gap q A (ℓ.whole L))

def charges (T : Plan) (ℓ : Layout H) (h C a k : ℕ) (θ : ℝ) (q : Tip (Site L) p) :=
  (cells ℓ L h).eval (fare q C a k (T.rad ℓ) θ) +
    fare q C a k (T.rad ℓ) θ (ℓ.whole L)

theorem field_eq (T : Plan) (ℓ : Layout H) (h C a k : ℕ) (θ : ℝ) (q : Tip (Site L) p) :
    field T ℓ h C a k θ q = dispersion ℓ h q - charges T ℓ h C a k θ q := by
  simp only [field,dispersion,charges,cells,Weighted.push_eval,unpaid,Weighted.eval_sub,
    Weighted.eval_add,Weighted.const_eval _ (unif_total _)]

theorem split_gap (hl : l ≤ ℓ.d) (hh : h ≤ l) (he : n ≤ l) (q : Tip (Site L) p) :
    dispersion ℓ h q ≤ 2 * ((unif (ℓ.Index l)).eval
      (fun i => dispersion (ℓ.crop he i) h q) + dispersion ℓ l q) := by
  rw [dispersion,← nested hl hh he,dispersion,cells,Weighted.push_eval,← Weighted.eval_add,
    ← Weighted.eval_mul]
  refine (unif _).eval_mono fun i _ => ?_
  rw [dispersion,← (cells (ℓ.crop he i) L h).const_eval (cells_total _ _ _)
    (gap q (ℓ.area L l i) (ℓ.whole L)),← Weighted.eval_add,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun A _ => triangle q A (ℓ.area L l i) (ℓ.whole L)

end Mott.Profile
