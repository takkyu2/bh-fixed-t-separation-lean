module

public import Sweep.TagSector

/-! # Removing one prescribed cycle from the second factorial moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512


variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p q k n : ℕ}


theorem span_lift (f : Equiv.Perm X) (g : Equiv.Perm Y) (e : X → Y)
    (hi : Function.Injective e) (he : ∀ i, g (e i) = e (f i)) (x : X) :
    span g (e x) = span f x := by
  have hp (l : ℕ) : (g^l) (e x) = e ((f^l) x) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [pow_succ',pow_succ' f,Perm.mul_apply,Perm.mul_apply,ih,he]
  let u : {y // f.SameCycle x y} → {y // g.SameCycle (e x) y} := fun a => ⟨e a.1,by
    obtain ⟨a,ha⟩ := a
    obtain ⟨l,rfl⟩ := ha.exists_nat_pow_eq
    dsimp
    rw [← hp]
    exact Perm.sameCycle_pow_right.mpr .rfl⟩
  have hu : Function.Bijective u := by
    constructor
    · exact fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
    rintro ⟨y,hy⟩
    obtain ⟨l,rfl⟩ := hy.exists_nat_pow_eq
    exact ⟨⟨(f^l) x,Perm.sameCycle_pow_right.mpr .rfl⟩,Subtype.ext (hp l).symm⟩
  exact (Fintype.card_congr (Equiv.ofBijective u hu)).symm

theorem span_same {σ : Equiv.Perm X} {x y : X} (hh : σ.SameCycle x y) :
    span σ x = span σ y :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun _ =>
    ⟨fun h => hh.symm.trans h,fun h => hh.trans h⟩))

theorem remove_length (e : Index (k+1) p ≃ X) (τ : Equiv.Perm (Fin p)) :
    countLength (seamPerm e τ) (k+1) = (k+1:ℕ) + countLength τ (k+1) := by
  have ha : rooted (seamPerm e τ) (e (.inl 0)) e := ⟨rfl,fun i => by rw [carried]; rfl⟩
  have hl (i : Fin (k+1)) : span (seamPerm e τ) (e (.inl i)) = k+1 := by
    rw [ha.seat_at i]
    exact (span_same (seat (seamPerm e τ) (e (.inl 0)) i).2).symm.trans ha.length
  have hr (i : Fin p) : span (seamPerm e τ) (e (.inr i)) = span τ i :=
    span_lift τ (seamPerm e τ) (fun a => e (.inr a))
      (fun _ _ h => Sum.inr.inj (e.injective h)) (fun j => by rw [carried]; rfl) i
  rw [countLength,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [hl,hr,countLength]

end Sweep.Loops

