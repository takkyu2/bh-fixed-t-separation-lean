module

public import Sweep.Escort

/-! # Agreement of bulk fibres, oriented currents and kernel entries -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {z : ↥(P.bulk x.2)} {w' : ↥(Q.bulk y.2)}

namespace companions
variable (h : P.companions Q hl hm j t x y)
include h


theorem room : j ≤ R := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h.2.2.2)

theorem fitted :
    Tether hl hm (P.site x.2) (Q.site y.2) x.1 y.1 j (P.alongside Q hl hm j t x y) := by
  have ht := at_lens h.2.2.1 h.2.2.2
  have hj : j ≤ j+t^8000 := Nat.le_add_right _ _
  refine ⟨ht.pair.sub _ _,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,e⟩ := ht.here z (hz.trans hj)
    exact ⟨⟨w,(h.alike e hz).mp z.property⟩,e⟩
  · intro w hw
    obtain ⟨z,e⟩ := ht.there w (hw.trans hj)
    exact ⟨⟨z,(h.alike e ((ht.height e).trans_le hw)).mpr w.property⟩,e⟩
  exact fun _ _ e => e.1.2.1

theorem rows :
    EqualRows (distAt (P.site x.2) x.1) j (P.alongside Q hl hm j t x y)
      (P.network x.2) (Q.network y.2) :=
  (at_lens h.2.2.1 h.2.2.2).equalRows (P.invariant x.2) (Q.invariant y.2)
    h.alike (Nat.le_add_right _ _)

theorem drive_eq (e : P.alongside Q hl hm j t x y z w') (i : Axis) :
    P.drive x.2 i z = Q.drive y.2 i w' :=
  (at_lens h.2.2.1 h.2.2.2).value e i

theorem anchor (e : P.alongside Q hl hm j t x y z w') (hz : distAt (P.site x.2) x.1 z + 2 ≤ j)
    (f : ↥(Q.bulk y.2) → ℝ) (c : ℝ) :
    balanceAt (P.network x.2) (replay (P.alongside Q hl hm j t x y) (fun w => f w-c)) z =
      balanceAt (Q.network y.2) f w' :=
  h.fitted.anchored (P.markov _) (Q.markov _) (P.network_cubic _).1 (Q.network_cubic _).1
    h.rows e hz f c

end companions

end Mott.Scene.Trial
