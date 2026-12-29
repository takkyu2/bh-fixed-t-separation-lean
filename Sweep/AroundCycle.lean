module

public import Sweep.FixedImages

/-! # The rooted orbit is indexed by its successive iterates, including a singleton -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p k n : ℕ}

open Function

def span (σ : Equiv.Perm X) (a : X) : ℕ := Fintype.card {x // σ.SameCycle a x}

variable (σ : Equiv.Perm X) (a : X)

omit [DecidableEq X] in
theorem period_pos : 0 < minimalPeriod σ a := by
  have hh : IsPeriodicPt σ (orderOf σ) a := by
    change σ^[orderOf σ] a = a
    rw [← Equiv.Perm.coe_pow,pow_orderOf_eq_one]; rfl
  exact hh.minimalPeriod_pos (orderOf_pos σ)

def seat (i : Fin k) : {x // σ.SameCycle a x} :=
  ⟨(σ ^ i.val) a,Equiv.Perm.sameCycle_pow_right.mpr .rfl⟩

omit [DecidableEq X] in
theorem seat_bijective (hk : k = minimalPeriod σ a) : Bijective (seat σ a (k := k)) := by
  constructor
  · intro i j he
    have hh : σ^[i.val] a = σ^[j.val] a := by
      simpa only [seat,Equiv.Perm.coe_pow] using congrArg Subtype.val he
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (hk ▸ i.isLt)
      (hk ▸ j.isLt) hh)
  rintro ⟨x,hx⟩
  obtain ⟨l,rfl⟩ := hx.exists_nat_pow_eq
  refine ⟨⟨l % minimalPeriod σ a,by rw [hk]; exact Nat.mod_lt _ (period_pos _ _)⟩,?_⟩
  apply Subtype.ext
  simp only [seat,Equiv.Perm.coe_pow]
  exact iterate_mod_minimalPeriod_eq

theorem span_eq : span σ a = minimalPeriod σ a := by
  let e := Equiv.ofBijective (seat σ a) (seat_bijective _ _ rfl)
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

theorem along_seat (hk : span σ a = k+1) (i : Fin (k+1)) :
    σ (seat σ a i) = (seat σ a (finRotate _ i)).val := by
  cases i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    change σ ((σ ^ k) a) = a
    rw [← Equiv.Perm.mul_apply,← pow_succ',Equiv.Perm.coe_pow,← hk,span_eq]
    exact iterate_minimalPeriod
  | cast i =>
    rw [show finRotate (k+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change σ ((σ ^ i.val) a) = (σ ^ (i.val+1)) a
    rw [pow_succ',Equiv.Perm.mul_apply]

end Sweep.Loops

