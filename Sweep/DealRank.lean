module

public import Sweep.DealLaw

/-! # The next slot rank only uses the list of incoming keys and one site seed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} (C : Book τ M K n m p' d)
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}


def assignKey (δ : Dice K n m) (t : Stamp n m) (A : Finset SlotKey) (b : SlotKey)
    (a : Fin (K+1)) (hc : #A = a.val) (hb : b ∈ A) :=
  (δ t a (Finset.equivFinOfCardEq hc ⟨b,hb⟩)).val

omit [NeZero K] in
theorem assignKey_eq {δ ε : Dice K n m} {u : Stamp n m} {A F : Finset SlotKey}
    {b e : SlotKey} {a f : Fin (K+1)} {hc : #A = a.val} {hc' : #F = f.val}
    {hb : b ∈ A} {hb' : e ∈ F}
    (hδ : δ = ε) (ht : t = u) (ha : A = F) (he : b = e) :
    assignKey δ t A b a hc hb = assignKey ε u F e f hc' hb' := by
  have hf : a = f := Fin.ext (hc.symm.trans ((congrArg Finset.card ha).trans hc'))
  subst_vars
  rfl

theorem roll_formula (ξ : Noise L K n m) (s : Port p n m) :
    B.rank (dial (B.rollReel ξ) s) =
      assignKey (ξ (B.chart.dest s)) s.1 (B.keys s.1 (B.chart.dest s))
        (B.slotKey s) (B.degree s.1 (B.chart.dest s)) (B.keys_card _ _)
        (B.mem_keys.mpr ⟨s.2,rfl,rfl⟩) :=
  B.roll_label ξ (t := s.1) (x := B.chart.dest s) ⟨s.2,rfl⟩

theorem linked_rank (hs : ξ (B.chart.dest s) = η (C.chart.dest w)) (ht : s.1 = w.1)
    (ha : B.keys s.1 (B.chart.dest s) = C.keys w.1 (C.chart.dest w))
    (he : B.slotKey s = C.slotKey w) :
    B.rank (dial (B.rollReel ξ) s) = C.rank (dial (C.rollReel η) w) := by
  rw [B.roll_formula,C.roll_formula]
  exact assignKey_eq hs ht ha he

end Mott.Book
