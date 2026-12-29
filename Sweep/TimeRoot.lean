module

public import Sweep.Recut
public import Sweep.UniformRoot

/-! # Following a rooted physical cycle through a translated time origin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


namespace Recut
variable {S A : Type} [Fintype S] [DecidableEq S] {K n m p L : ℕ}
  {B : Matrix S S ℝ} {h t w r : ℝ}
variable (l : Fin (m+1))

def forward (z : Port p n m) : Port p n m := ((z.1.1+l,z.1.2),z.2)

theorem step (π : Reel p n m) (z : Port p n m) :
    forward l (dial (move l _ π) z) = dial π (forward l z) := by
  rcases z with ⟨⟨j,i⟩,a⟩
  cases i using Fin.lastCases with
  | cast i => simp only [forward,dial_apply,tick_middle]; rfl
  | last => simp only [forward,dial_apply,tick_edge,finRotate_apply,add_right_comm j 1 l]; rfl

theorem section_moved (π : Reel p n m) (a b : Fin p)
    (he : (turn (move l _ π)).SameCycle (offsetPerm π (l,0) a) b) :
    (dial π).SameCycle (sectionAt (0,0) a) (sectionAt (l,0) b) := by
  have hs := (dial_section _ _ _).mpr he
  have h' : (dial π).SameCycle (forward l (sectionAt (0,0) (offsetPerm π (l,0) a)))
      (forward l (sectionAt (0,0) b)) := by
    exact follow (A := fun z => (dial π).SameCycle
      (forward l (sectionAt (0,0) (offsetPerm π (l,0) a))) (forward l z))
      .rfl hs (fun z hi => by rw [step]; exact Perm.sameCycle_apply_right.mpr hi)
  change (dial π).SameCycle ((0+l,0),offsetPerm π (l,0) a) ((0+l,0),b) at h'
  rw [zero_add] at h'
  exact (mark_same π (l,0) a).trans h'

open Wind
variable {τ : Type} [NeZero K] [NeZero p] {d : ℕ} (B₀ : Book τ L K n m p d)

def entry (π : Reel p n m) : Tip (Site L) p := (B₀.chart.profile (l,0), turn (move l _ π))

variable {ι : Type} [Fintype ι] [NeZero L]

omit [NeZero L] [NeZero p] in
theorem observed (f : Tip (Site L) p → ℝ) (π : Reel p n m) :
    expandTip f (initial (move l _ B₀.z)) (turn (move l _ π)) = f (entry l B₀ π) := by
  have he : initial (move l _ B₀.z) = (B₀.chart.profile (l,0)).val := by
    change input (B₀.z (0+l) 0) = _
    rw [zero_add]
    exact B₀.chart.source (l,0)
  rw [he,expandTip,dite_eq_left (B₀.chart.profile (l,0)).2]
  rfl

omit [NeZero L] in
theorem averaged (A : ι → Weighted (Site L)) (ζ : ℝ) (π : Reel p n m) :
    expandTip (uniformBox ζ A) (initial (move l _ B₀.z)) (turn (move l _ π)) =
    (unif (Fin p)).eval (fun a => oneBox ζ A (offsetPerm π (l,0) a) (entry l B₀ π)) := by
  rw [observed,uniformBox]
  exact (unif_equiv (offsetPerm π (l,0)) (fun a => oneBox ζ A a (entry l B₀ π))).symm

end Recut
end Mott

