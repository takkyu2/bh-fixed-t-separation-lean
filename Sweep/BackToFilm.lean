module

public import Sweep.StripChance

/-! # Recovering the physical section of the compressed circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {ι τ : Type} {p k N M l₀ n m d L K : ℕ}

namespace Lane

def dropTag (v : Fin ((k+1)*p)) : Port p 0 k := (((view v).1,0),(view v).2)

variable [DecidableEq ι] (D : Stage ι (Fin (k+1) × τ) p) (α : Stamp N M ≃ τ)
  (c : Toss ι) (ξ : Wiring p)

omit [DecidableEq ι] in
theorem unroll (v : Fin ((k+1)*p)) :
    dropTag ((next k ξ * turn ((level D α).reel c)) v) =
      tours D α c ξ (dropTag v) := by
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective v
  change dropTag ((next k ξ * turn ((level D α).reel c)) (join i a)) =
    tours D α c ξ (dropTag (join i a))
  rw [Perm.mul_apply,level_turn,next_apply]
  simp only [dropTag,view_join,tours,dial_apply,outer,Perm.mul_apply]
  change _ = (tick 0 k (i,Fin.last 0),_)
  rw [tick_edge]
  simp [move,seamOnly,terminal]

theorem recover {a b : Fin p}
    (he : (vehicle D α c ξ).SameCycle (initial k N M a) (initial k N M b)) :
    (ξ * cascade (fun i => turn (batch D α c i))).SameCycle a b := by
  let f := outer ξ (fun i => turn (batch D α c i))
  have ht := ((level D α).machine_section (next k ξ) c (join 0 a) (join 0 b)).mp he
  have hh : (tours D α c ξ).SameCycle (dropTag (join (0 : Fin (k+1)) a))
      (dropTag (join (0 : Fin (k+1)) b)) := by
    refine follow (A := fun u => (tours D α c ξ).SameCycle (dropTag (join (0 : Fin (k+1)) a)) (dropTag u)) .rfl ht ?_
    intro z hz
    rw [unroll]
    exact Perm.sameCycle_apply_right.mpr hz
  rw [← outer_period]
  apply (dial_section _ _ _).mp
  simp only [dropTag,view_join] at hh
  exact hh

end Lane

namespace Book
variable [NeZero K] [NeZero p] [DecidableEq τ]
  (B : Book (Fin (k+1) × τ) L K n m p d) {π : Reel p n m}
  (α : Stamp N M ≃ τ) (hπ : B.chart.Follows π) (c : Toss B.Mark)

theorem return_physical (ho : StrictMono (fun i => B.cal.layer (Lane.order k α i)))
    {a b : Fin p}
    (hs : (Lane.vehicle (B.panel hπ) α c (turn π)).SameCycle
      (Lane.initial k N M a) (Lane.initial k N M b)) :
    (turn (B.contacts.replace c π)).SameCycle a b := by
  rw [B.turn_layers hπ,Lane.products _ _ _ _ ho]
  exact Lane.recover _ _ _ _ hs

end Book
end Mott

