module

public import Sweep.ParcelStep

/-! # Extending small displacements to a full box in a fixed number of steps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast

theorem dist_triangle (s : ℕ) (X Y Z : Point) :
    dist P s X Z ≤ 2*(dist P s X Y + dist P s Y Z) := by
  simp only [dist,← P.law.eval_add,← P.law.eval_mul]
  exact P.law.eval_mono fun q _ => triangle q _ _ _

theorem travel {w : ℝ} (hw : 0 ≤ w) (hc : ∀ X : Point, (∀ i, X i ≤ c) → dist P s 0 X ≤ w)
    (d : ℕ) (X : Point) (hx : ∀ i, X i ≤ d*c) : dist P s 0 X ≤ 4^d*w := by
  induction d generalizing X with
  | zero =>
    have he : X = 0 := funext fun i => by have := hx i; simp_all
    simp [dist,he,gap_refl,Weighted.eval_const,hw]
  | succ d ih =>
    let Y := fun i => min (X i) c
    let Z := fun i => X i - c
    have hz (i) : Z i ≤ d*c := by
      have := hx i
      rw [Nat.succ_mul] at this
      unfold Z; omega
    have he : Z+Y = X := funext fun i => by rw [Pi.add_apply]; unfold Z Y; omega
    have hh := dist_add P s 0 Z Y
    rw [zero_add,he] at hh
    refine (dist_triangle P s 0 Y X).trans ?_
    rw [hh,pow_succ]
    have ht := le_mul_of_one_le_left hw (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := d))
    linarith only [ht,ih Z hz,hc Y (fun i => min_le_right _ _)]

variable {H h : ℕ} {ℓ : Layout H}

theorem fromBox_eval (ℓ : Layout H) (h : ℕ) :
    P.law.eval (dispersion ℓ h) =
      (∑ X ∈ ℓ.nodes h, fromBox P (ℓ.sideAt h) (ℓ.whole L) X) / ((ℓ.b^(ℓ.d-h):ℕ):ℝ)^3 := by
  unfold dispersion cells
  simp only [Weighted.push_eval]
  rw [P.law.eval_swap]
  let f := fromBox P (ℓ.sideAt h) (ℓ.whole L)
  change (unif _).eval (fun i => f (ℓ.root h i)) = _
  rw [← Weighted.push_eval]
  exact Layout.group_eval ℓ h f

def travelCost (b : ℕ) := (4:ℝ)^(18*b)*32

theorem on_grid (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d)
    (X : Point) (hx : ∀ i, X i ≤ L / ℓ.sideAt h) :
    dist P (ℓ.sideAt h) 0 X ≤ travelCost ℓ.b * P.law.eval (dispersion ℓ h) := by
  let e := ℓ.b^(ℓ.d-h)
  have he : 2 ≤ e := le_trans (show 2 ≤ ℓ.b by have := ℓ.scale.wide; omega) (Nat.le_self_pow (by omega) _)
  have hz : ℓ.sideAt ℓ.d = e * ℓ.sideAt h := by
    unfold e
    rw [mul_comm,Layout.sideAt,Layout.sideAt,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hh.le]
  have hc : L / ℓ.sideAt h ≤ 18*ℓ.b*(e/2) := by
    rw [hz,← Nat.mul_assoc] at hw
    rw [mul_comm _ (ℓ.sideAt h)] at hw
    refine (Nat.div_le_of_le_mul hw).trans ?_
    have hn : e ≤ 3*(e/2) := by omega
    exact (Nat.mul_le_mul_left (6*ℓ.b) hn).trans_eq (by ring)
  have hn : 0 ≤ P.law.eval (dispersion ℓ h) :=
    P.law.eval_nonneg fun q _ => Weighted.eval_nonneg _ fun _ _ => gap_pos _ _ _
  rw [travelCost,mul_assoc]
  refine travel P (c := e/2) (by positivity) ?_ _ _ (fun i => (hx i).trans hc)
  intro Y hy
  rw [fromBox_eval,Layout.nodes,tiles_cube]
  exact adjacent_dist P (by omega : 0 < e) hy _ _ _

end Mott.Profile
