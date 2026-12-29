module

public import Sweep.AroundCycle

/-! # Completing the ordered names of a cycle to an arbitrary full labeling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p k n : ℕ}

variable {σ : Equiv.Perm X} {a : X} {e : Index (k+1) p ≃ X}

def along (σ : Equiv.Perm X) (e : Index k p ≃ X) :=
  ∀ i : Fin k, σ (e (.inl i)) = e (.inl (finRotate k i))

def rooted (σ : Equiv.Perm X) (a : X) (e : Index (k+1) p ≃ X) :=
  e (.inl 0) = a ∧ along σ e

namespace rooted

omit [Fintype X] [DecidableEq X] in
theorem seat_at (h : rooted σ a e) (i : Fin (k+1)) :
    e (.inl i) = (seat σ a i).val := by
  induction i using Fin.induction with
  | zero => exact h.1
  | succ j ih =>
    have he : finRotate (k+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [← he,← h.2,ih,he]
    change σ ((σ ^ j.val) a) = (σ ^ (j.val+1)) a
    rw [pow_succ',Equiv.Perm.mul_apply]

theorem length (h : rooted σ a e) : span σ a = k+1 := by
  have hb : Function.Bijective (seat σ a (k := k+1)) := by
    constructor
    · intro i j hij
      exact Sum.inl.inj (e.injective (by rw [h.seat_at,h.seat_at,hij]))
    rintro ⟨y,hy⟩
    obtain ⟨l,rfl⟩ := hy.exists_nat_pow_eq
    have he : ∃ i : Fin (k+1), e (.inl i) = (σ^l) a := by
      clear hy
      induction l with
      | zero => exact ⟨0,h.1⟩
      | succ l ih =>
        obtain ⟨i,hi⟩ := ih
        exact ⟨finRotate _ i,by rw [pow_succ',Equiv.Perm.mul_apply,← hi,h.2]⟩
    obtain ⟨i,hi⟩ := he
    exact ⟨i,Subtype.ext ((h.seat_at i).symm.trans hi)⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ hb)).symm.trans (Fintype.card_fin _)

theorem exists_base (hn : Fintype.card X = k+1+p) (hk : span σ a = k+1) :
    ∃ e : Index (k+1) p ≃ X, rooted σ a e := by
  let u := Equiv.ofBijective (seat σ a (k := k+1))
    (seat_bijective σ a (hk.symm.trans (span_eq _ _)))
  have hc : Fintype.card {x // ¬σ.SameCycle a x} = p := by
    rw [Fintype.card_subtype_compl,hn,show Fintype.card {x // σ.SameCycle a x} = k+1 from hk]
    omega
  let v := Fintype.equivOfCardEq ((Fintype.card_fin p).trans hc.symm)
  exact ⟨(Equiv.sumCongr u v).trans (Equiv.sumCompl _),rfl,along_seat _ _ hk⟩

omit [Fintype X] [DecidableEq X] in
theorem same (h : rooted σ a e) (u : Index (k+1) p ≃ X) :
    rooted σ a u ↔ ∀ i, u (.inl i) = e (.inl i) := by
  constructor
  · exact fun h' i => (h'.seat_at i).trans (h.seat_at i).symm
  intro he
  exact ⟨(he 0).trans h.1,fun i => by rw [he,h.2,he]⟩

end rooted
end Sweep.Loops

