module

public import Sweep.DealUniform
public import Mott.Seats

/-! # Local permutation coordinates for incoming and departing slots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}


abbrev Dice (K n m : ℕ) := Stamp n m → (a : Fin (K+1)) → Perm (Fin a.val)
abbrev Noise (L K n m : ℕ) := Site L → Dice K n m

abbrev Incoming (t : Stamp n m) (x : Site L) :=
  {i : Fin p // B.chart.dest (t,i) = x}

abbrev Departing (t : Stamp n m) (x : Site L) :=
  {i : Fin p // B.chart.site (tick n m t,i) = x}

def degree (t : Stamp n m) (x : Site L) : Fin (K+1) :=
  ⟨number (B.chart.profile (tick n m t)) x,
    Nat.lt_succ_of_le ((number_le _ _).trans B.slots)⟩

def outIndex (t : Stamp n m) (x : Site L) :
    B.Departing t x ≃ Fin (B.degree t x).val :=
  let u := B.chart.profile (tick n m t)
  let e : {a : Slots u // a.1 = x} ≃ Fin (number u x) :=
    { toFun := fun a => a.2 ▸ a.1.2
      invFun := fun j => ⟨⟨x,j⟩,rfl⟩
      left_inv := by rintro ⟨⟨z,j⟩,(h : z = x)⟩; subst z; rfl
      right_inv := fun _ => rfl }
  ((frame u).subtypeEquivOfSubtype (p := fun a => a.1 = x)).trans e

theorem outIndex_val (i : B.Departing t x) :
    (B.outIndex t x i).val = B.rank (tick n m t,i.val) := by
  obtain ⟨i,rfl⟩ := i
  rfl

def routeIndex (hf : B.chart.Follows π) (t : Stamp n m) (x : Site L) :
    B.Incoming t x ≃ B.Departing t x :=
  (π t.1 t.2).subtypeEquiv fun i =>
    iff_of_eq (congrArg (· = x) (hf (t,i)).symm)

theorem has_follow : ∃ π, B.chart.Follows π := by
  by_contra! h
  have he := spool_total B.slots B.z
  rw [Weighted.total,sum_eq_zero (fun π _ => by
    rw [B.chart.spool_weight,ite_eq_right (h π)])] at he
  exact zero_ne_one he

theorem incoming_count (t : Stamp n m) (x : Site L) :
    Fintype.card (B.Incoming t x) = (B.degree t x).val := by
  obtain ⟨π,hπ⟩ := B.has_follow
  exact (Fintype.card_congr ((B.routeIndex hπ t x).trans
    (B.outIndex t x))).trans (Fintype.card_fin _)

end Mott.Book
