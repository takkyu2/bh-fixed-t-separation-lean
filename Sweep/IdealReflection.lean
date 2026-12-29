module

public import Sweep.Identities

/-! # An involution reflecting exactly one cycle, with the cut fixed -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def reflectPoint (x : Site L) : Site L := fun i => Fin.rev (x i)

theorem reflect_twice (x : Site L) : reflectPoint (reflectPoint x) = x := by
  funext i; exact Fin.rev_rev _

theorem reflected_rotation (a : Fin L) :
    finRotate L (Fin.rev (finRotate L a)) = Fin.rev a ∧
      ((Fin.rev (finRotate L a)).val + 1 = L ↔ a.val+1 = L) := by
  have h := Mott.rotate_lift a
  have h' := Mott.rotate_lift (Fin.rev (finRotate L a))
  constructor
  · apply Fin.ext
    simp only [Fin.val_rev] at *
    split_ifs at h h' <;> omega
  simp only [Fin.val_rev]
  split_ifs at h <;> omega

theorem ahead_reflected (x : Site L) (i : Axis) :
    ahead (reflectPoint (ahead x i)) i = reflectPoint x := by
  funext a
  by_cases ha : a = i
  · subst a; simp only [reflectPoint,ahead,Function.update_self,(reflected_rotation _).1]
  simp [reflectPoint,ahead,ha]

def reflectEdge (e : Edge L) : Edge L :=
  (reflectPoint (ahead e.1 e.2.1),e.2.1,!e.2.2)

theorem edge_twice (e : Edge L) : reflectEdge (reflectEdge e) = e := by
  simp [reflectEdge,ahead_reflected,reflect_twice]

theorem reflect_src (e : Edge L) : src (reflectEdge e) = reflectPoint (src e) := by
  rcases e with ⟨x,i,_|_⟩ <;> simp [reflectEdge,src,ahead_reflected]

theorem reflect_dst (e : Edge L) : dst (reflectEdge e) = reflectPoint (dst e) := by
  rcases e with ⟨x,i,_|_⟩ <;> simp [reflectEdge,dst,ahead_reflected]

theorem reflect_cross (e : Edge L) (j : Label L) (i : Axis) :
    crossing (some (reflectEdge e,j)) i = -crossing (some (e,j)) i := by
  rcases e with ⟨x,a,b⟩
  by_cases h : a = i
  · subst a
    simp only [crossing,Option.elim_some,reflectEdge,reflectPoint,ahead,Function.update_self,
      signStep,(reflected_rotation _).2]
    cases b <;> split_ifs <;> norm_num at *
  simp [crossing,reflectEdge,signStep,h]


end Bose
end Sweep
