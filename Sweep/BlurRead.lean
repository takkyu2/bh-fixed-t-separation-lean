module

public import Sweep.BlurWindow

/-! # Triple averaging of a local field is itself a local field -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch
variable {R k j l : ℕ} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d}

set_option exponentiation.threshold 200000
variable {b : ℕ}



def restrict (f : Disk j → Disk R) (z : Spatial.Survey R K n m) : Spatial.Survey j K n m where
  seats t a k b := z.seats t (f a) k (f b)
  gates t a b := z.gates t (f a) (f b)
  rolls a := z.rolls (f a)

omit [DecidableEq τ] in
theorem part (hl : width R ≤ L) (h : j+3*b ≤ R) (x : Root τ L K n m d)
    (u : Site b) :
    restrict (innerDisk h u) (record hl x) =
      record ((width_le ((Nat.le_add_right _ _).trans h)).trans hl)
        (x.1+Spatial.offset L u,x.2) := by
  apply Spatial.Survey.ext <;> simp only [record,Book.recordAt,restrict,survey,inner_point]

omit [DecidableEq τ] in
theorem ReadsAt.block {F : Field τ K n m d} (h : ReadsAt j F) (hr : j+3*b ≤ R) :
    ReadsAt R (τ := τ) (K := K) (n := n) (m := m) (d := d)
      (fun L _ => Scene.block b (F L)) := by
  intro L M iL iM hl hm x y he
  unfold Scene.block Spatial.smooth
  refine Weighted.eval_congr _ fun u _ => ?_
  have ht := congrArg (restrict (innerDisk hr u)) he
  rw [part,part] at ht
  exact h _ _ _ _ ht

omit [DecidableEq τ] in
theorem ReadsAt.broad {F : Field τ K n m d} (h : ReadsAt j F) (hr : j+9*b ≤ R) :
    ReadsAt R (τ := τ) (K := K) (n := n) (m := m) (d := d)
      (fun L _ => Scene.broad b (F L)) := by
  have hr' : j+3*b+3*b+3*b ≤ R := by omega
  have h₁ : ReadsAt (j+3*b) (τ:=τ) (K:=K) (n:=n) (m:=m) (d:=d)
      (fun L _ => Scene.block b (F L)) := ReadsAt.block h le_rfl
  have h₂ : ReadsAt (j+3*b+3*b) (τ:=τ) (K:=K) (n:=n) (m:=m) (d:=d)
      (fun L _ => Scene.block b (Scene.block b (F L))) := ReadsAt.block h₁ le_rfl
  intro L M iL iM hl hm x y he
  exact ReadsAt.block h₂ hr' hl hm x y he

end Mott.Scene
