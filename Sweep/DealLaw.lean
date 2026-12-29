module

public import Sweep.DealReel

/-! # A product of independent site seeds gives exactly the physical routing law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}


def assigned (hπ : B.chart.Follows π) (t : Stamp n m) (x : Site L) :=
  (B.inIndex t x).symm.trans ((B.routeIndex hπ t x).trans (B.outIndex t x))

def encodeReel (hπ : B.chart.Follows π) : Noise L K n m :=
  fun x t a => if h : a = B.degree t x then h.symm ▸ B.assigned hπ t x else 1

theorem encode_lane (hπ : B.chart.Follows π) (t : Stamp n m) (x : Site L) :
    B.lane (B.encodeReel hπ) t x = B.routeIndex hπ t x := by
  ext i
  simp [lane,encodeReel,assigned]

theorem roll_onto (hπ : B.chart.Follows π) : B.rollReel (B.encodeReel hπ) = π := by
  funext j i
  apply Equiv.ext
  intro u
  let a : B.Incoming (j,i) (B.chart.dest ((j,i),u)) := ⟨u,rfl⟩
  exact (B.roll_val (B.encodeReel hπ) a).trans (congrArg (fun f =>
    (f a).val) (B.encode_lane hπ (j,i) _))

theorem roll_event (ξ η μ : Noise L K n m) :
    B.rollReel (ξ*μ) = B.rollReel (η*μ) ↔ B.rollReel ξ = B.rollReel η := by
  rw [B.roll_equal,B.roll_equal]
  simp only [Pi.mul_apply,mul_left_inj]

theorem roll_law (f : Reel p n m → ℝ) :
    (unif (Noise L K n m)).eval (fun ξ => f (B.rollReel ξ)) =
      (spool B.slots B.z).eval f := by
  refine Spatial.group_projection _ B.roll_event _ (spool_total _ _)
    (fun _ => mem_univ _) (fun π _ he => ⟨_,B.roll_onto (B.chart.follows_of_ne he)⟩) ?_ f
  intro ξ
  rw [B.chart.spool_weight,B.chart.spool_weight,ite_eq_left (B.roll_follows _),
    ite_eq_left (B.roll_follows _)]

end Mott.Book
