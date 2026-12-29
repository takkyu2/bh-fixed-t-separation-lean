module

public import Sweep.ReserveRatio
public import Sweep.BagScale

/-! # Local observations unchanged by deletions of particles in a separate region -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  {F : Catalogue V Ω} {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A R : Finset Ω} {p : Ω} {x : V}
  {f : Finset Ω → ℝ} {b d v a C : ℝ}

omit [Fintype V] [DecidableEq Ω] in
theorem Candidates.restrict {R' : Finset Ω}
    (h : F.Candidates w D R d) (hs : R' ⊆ R) : F.Candidates w D R' d :=
  ⟨hs.trans h.sub,fun p hp q hq => h.unique p (hs hp) q (hs hq),
    fun p hp => h.small p (hs hp),fun p hp => h.few p (hs hp),h.bound⟩

def protectedOn (F : Catalogue V Ω) (D : Finset V) (R : Finset Ω) (f : Finset Ω → ℝ) :=
  ∀ p ∈ R, ∀ A ∈ F.bags (D \ F.ban p), f (insert p A) = f A

omit [Fintype V] in
theorem Local.protectedOn (h : F.Local T f) (hR : ∀ p ∈ R, Disjoint T (F.supp p)) :
    F.protectedOn D R f := by
  intro p hp A _
  refine h.2 _ _ fun q hq => ?_
  have hn : q ≠ p := by
    rintro rfl
    obtain ⟨x,hx,hx'⟩ := hq
    exact disjoint_left.mp (hR q hp) hx hx'
  rw [mem_insert,or_iff_right hn]

omit [Fintype V] in
theorem protectedOn.balance (hf : F.protectedOn D R f) (hw : ∀ p, 0 ≤ w p)
    (hr : R ⊆ F.objects D) (hq : ∀ p ∈ R, Q p = -1) (k : ℤ) :
    (F.law hw D).eval (fun A => count R A * (flag (k < charge Q A + 1) * f A)) =
      (F.law hw D).eval (fun A => F.avail w D R A * (flag (k < charge Q A) * f A)) := by
  rw [law_eval,law_eval,F.mark_int w hr,F.avail_int]
  refine sum_congr rfl fun p hp => congrArg (w p * ·) ?_
  refine sum_congr rfl fun A hA => congrArg ((∏ p ∈ A, w p) * ·) ?_
  have he : charge Q (insert p A) + 1 = charge Q A := by
    rw [charge,charge,sum_insert (F.fresh (hr hp) hA),hq p hp]
    omega
  dsimp only
  rw [he,hf p hp A hA]

theorem protectedOn.compare (hf : F.protectedOn univ R f) (hw : ∀ p, 0 ≤ w p)
    (hr : R ⊆ F.objects univ) (hq : ∀ p ∈ R, Q p = -1)
    (h : (F.law hw univ).Regular (charge Q) (count R) (F.avail w univ R) b v a)
    (hc : F.partition w univ ≤ C * v * F.coeff w Q univ 0) (k : ℤ) :
    (F.marked w Q k f)^2 ≤ 2 * b^3 * C^2 * F.localMean w univ (fun A => f A ^ 2) :=
  h.slice_local (zero_lt_one.trans_le (F.coeff_zero hw Q univ))
    (F.partition_pos hw _) hc k (hf.balance hw hr hq k)

end Mott.Catalogue
