module

public import Sweep.PaceReal
public import Sweep.PlantRealized

/-! # A single displacement budget valid in all translates and at both gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

variable [NeZero p] (hc : B.Framed h)


variable {U : ℕ} (ha : B.Aligned π) (c : Toss B.Mark)

variable (hu : B.boundedBands h U) [DecidableEq τ] (α : Stamp N M ≃ τ)
open Atlas.Stack

def stops (π : Reel p n m) (z : Port ((k+1)*p) N M) := B.station h π z.2

omit [NeZero p] [DecidableEq τ] in
theorem stop_initial (a : Fin p) :
    B.stops h π (Lane.initial k N M a) = B.address a := by
  change B.station h π (Lane.join 0 a) = _
  rw [station_join,local_zero]

include ha hc hu

theorem station_speed (z : Port ((k+1)*p) N M) :
    separation (B.stops h π z)
      (B.stops h π (Lane.vehicle (B.panel ha.follows) α c (turn π) z)) ≤ U := by
  obtain ⟨t,u⟩ := z
  obtain ⟨⟨b,u⟩,rfl⟩ := finProdFinEquiv.surjective u
  change separation (B.station h π (Lane.join b u))
    (B.station h π (Lane.vehicle (B.panel ha.follows) α c (turn π) (t,Lane.join b u)).2) ≤ U
  rw [station_join]
  obtain ⟨Q,hq,hh,ht⟩ := hu.2 b (B.localAddr h π b u)
  by_cases hn : Q (B.localAddr h π b u) ↔
      Q (B.station h π (Lane.vehicle (B.panel ha.follows) α c (turn π) (t,Lane.join b u)).2)
  · exact ht _ (hn.mp hh)
  exact (edge_dist (B.vigil_drive h hc ha c α t u hq hn)).trans hu.1

theorem orbit_speed (a : Fin p) (j : ℕ) :
    separation (B.address a) (B.stops h π
      ((Lane.vehicle (B.panel ha.follows) α c (turn π)^j) (Lane.initial k N M a))) ≤ j*U := by
  induction j with
  | zero =>
    rw [pow_zero,Perm.one_apply,stop_initial,sep_self]
    exact Nat.zero_le _
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,Nat.succ_mul j U]
    exact (sep_triangle _ _ _).trans (Nat.add_le_add ih (B.station_speed h hc ha c hu α _))

omit ha hc hu [DecidableEq τ] in
theorem stamp_count (α : Stamp N M ≃ τ) [Fintype τ] :
    Fintype.card (Fin (k+1) × τ) = week (k+1) N M := by
  rw [Fintype.card_prod,Fintype.card_fin,← Fintype.card_congr α]
  simp [Stamp,week]

end Book
end Mott
