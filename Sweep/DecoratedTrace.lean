module

public import Sweep.DecoratedBlock

/-! # Taking the symmetric canonical trace only on the unmarked coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
  [Fintype I] [DecidableEq I] {p n m k K : ℕ} {R : Record S A}

def pinned (R : Record S A) (p : ℕ) (a : A) :=
  if ∑ x, R.first a x = p then R.wt a * glue (R.last a) (R.first a) else 0

omit [DecidableEq S] [Fintype A] in
theorem pinned_eq (h : R.Preserves) (p : ℕ) (a : A) :
    pinned R p a = ∑ u : Occ S p, R.part u u a := by
  rw [pinned,← Record.one_sum h]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · simp [Record.part,glue]
  intro v _ hv
  have hh : v.val ≠ u.val := fun e => hv (Subtype.ext e)
  rw [glue,ite_eq_right hh,mul_zero]

def joined (H : Joint I S p) (π : Equiv.Perm I) := ∑ i, symTrace (entry H i (π i))

def cut (W : Matrix I I ℝ) (π : Equiv.Perm I) := ∑ i, W i (π i)

omit [DecidableEq I] in
theorem joined_eq {H : Joint I S p} (h : R.Preserves)
    {D : A → Matrix I I ℝ} (hs : Symmetric H) (he : project H = decorate R D p)
    (π : Equiv.Perm I) :
    joined H π = ∑ a, pinned R p a * cut (D a) π := by
  unfold joined cut
  simp only [forgetWire_trace (hs _ _),trace,diag_apply,pinned_eq h,mul_sum]
  rw [sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun u _ => congrArg (fun A => A (i,u) (π i,u)) he

theorem join_block {H : Joint I S p} (h : R.Preserves)
    {D : A → Matrix I I ℝ} (hs : Symmetric H) (he : project H = decorate R D p)
    (π : Equiv.Perm I) (n m : ℕ) :
    joined ((H^(n+1))^(m+1)) π =
      ∑ a, pinned ((R.block n).block m) p a * cut (run (run D) a) π := by
  refine joined_eq ((h.block n).block m) ((hs.pow _).pow _) ?_ _
  rw [project_pow (hs.pow _),project_pow hs,he,decorate_pow (h.block _),decorate_pow h]

end Mott.Tags

