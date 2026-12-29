module

public import Sweep.DealKeys

/-! # Reconstructing a physical reel from local permutations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}


def lane (ξ : Noise L K n m) (t : Stamp n m) (x : Site L) :
    B.Incoming t x ≃ B.Departing t x :=
  (B.inIndex t x).trans ((ξ x t (B.degree t x)).trans (B.outIndex t x).symm)

def rollReel (ξ : Noise L K n m) : Reel p n m :=
  fun j i => Equiv.ofFiberEquiv (f := fun a => B.chart.dest ((j,i),a))
    (g := fun a => B.chart.site (tick n m (j,i),a)) (B.lane ξ (j,i))

theorem roll_val (ξ : Noise L K n m) (i : B.Incoming t x) :
    B.rollReel ξ t.1 t.2 i.val = (B.lane ξ t x i).val := by
  obtain ⟨i,rfl⟩ := i
  rfl

theorem roll_follows (ξ : Noise L K n m) : B.chart.Follows (B.rollReel ξ) :=
  fun s => (B.lane ξ s.1 (B.chart.dest s) ⟨s.2,rfl⟩).property

theorem roll_label (ξ : Noise L K n m) (i : B.Incoming t x) :
    B.rank (dial (B.rollReel ξ) (t,i.val)) =
    (ξ x t (B.degree t x) (B.inIndex t x i)).val := by
  change B.rank (tick n m t,B.rollReel ξ t.1 t.2 i.val) = _
  rw [B.roll_val ξ i,← B.outIndex_val,lane,Equiv.trans_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply]

theorem roll_equal (ξ η : Noise L K n m) : B.rollReel ξ = B.rollReel η ↔
    ∀ x t, ξ x t (B.degree t x) = η x t (B.degree t x) := by
  constructor
  · intro h x t
    apply Equiv.ext
    intro a
    obtain ⟨i,rfl⟩ := (B.inIndex t x).surjective a
    exact Fin.ext (by rw [← B.roll_label ξ i,h,B.roll_label])
  intro h
  have he (t) (x) : B.lane ξ t x = B.lane η t x := by rw [lane,lane,h]
  unfold rollReel
  rw [funext (fun t => funext (he t))]

end Mott.Book
