module

public import Sweep.ParcelRate

/-! # Stationarity for squares and squared differences of actual cycle profiles -/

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

def beam (f : Site L → ℝ) : Observable L p :=
  fun x σ => Spray.squares (orbit σ) (fun i => f (x i))

omit [NeZero L] in
theorem beam_invariant (f : Site L → ℝ) : invariant (beam (p := p) f) := by
  intro x τ σ
  rw [beam,beam,Spray.expand,Spray.expand]
  symm
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => congrArg (f (x (τ i)) * ·) ?_
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun j _ => congrArg (f (x (τ j)) * ·) ?_
  refine congrArg flag (propext ?_)
  change Spray.group _ _ = Spray.group _ _ ↔ Spray.group _ _ = Spray.group _ _
  simp [Spray.group_eq,Perm.sameCycle_conj]

def combined (f : Site L → ℝ) : Observable L p :=
  fun x σ => Spray.focus σ (fun i => f (x i))

omit [NeZero L] in
theorem combined_invariant (f : Site L → ℝ) : invariant (combined (p := p) f) := by
  intro x τ σ
  exact congrArg₂ max (beam_invariant f x τ σ)
    (congrArg (· / (36:ℝ)) (Spray.peak_conj τ σ (fun i => f (x i))))

def advance (L d : ℕ) [NeZero L] (Y : Point) : Site L := fun i => ↑(Y i * d)

theorem inside_add (X Z : Point) (w : Site d) :
    inside L d (X+Z) w = inside L d X w + advance L d Z := by
  funext i
  change ((↑((X i + Z i) * d + (w i).val)):Fin L) =
    ↑(X i * d + (w i).val) + ↑(Z i * d)
  rw [Nat.add_mul,add_right_comm,Nat.cast_add]

theorem point_add (X Z : Point) (d : ℕ) (x : Site L) :
    point (boxLaw L d (X+Z)) (x + advance L d Z) = point (boxLaw L d X) x := by
  simp only [point,boxLaw,Weighted.push_eval,inside_add,add_left_inj]

def strength (P : MeshLaw (L^3) J (cubicRates L r) b t) (d : ℕ) (X : Point) :=
  P.law.eval (fun q => power q (boxLaw L d X))

def dist (P : MeshLaw (L^3) J (cubicRates L r) b t) (d : ℕ) (X Y : Point) :=
  P.law.eval (fun q => gap q (boxLaw L d X) (boxLaw L d Y))

theorem strength_const (d : ℕ) (X : Point) : strength P d X = strength P d 0 := by
  let F := fun Z => beam (p := L^3) (point (boxLaw L d Z))
  have hh := stationarity P (f := F 0) (g := F (0+X))
    (beam_invariant _) (beam_invariant _) (advance L d X) (by
      intro x σ; simp only [F,beam,point_add])
  rw [zero_add] at hh
  exact hh

theorem dist_add (d : ℕ) (X Y Z : Point) : dist P d (X+Z) (Y+Z) = dist P d X Y := by
  let F := fun V W => (fun x => point (boxLaw L d V) x - point (boxLaw L d W) x)
  exact stationarity P (combined_invariant (F X Y)) (combined_invariant (F (X+Z) (Y+Z)))
    (advance L d Z) (by intro x σ; simp only [combined,F,point_add])

end Mott.Profile
