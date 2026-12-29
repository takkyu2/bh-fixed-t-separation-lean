module

public import Sweep.CutWire

/-! # Contracting a circuit preserves every independent binary interchange -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {T : Finset α}

def compressed (hb : D.Built) (ha : Active D T) : Switches ι T where
  left i := ⟨D.left i,(ha i).1⟩
  right i := ⟨D.right i,(ha i).2⟩
  run c := reduced (D.run c) T
  toggle i x y h hh := by
    have ht := D.toggle i x y h hh
    have he := off_active D hb ha y x
    exact ⟨erase_transfer he _ _ ht.first,erase_transfer he _ _ ht.second,
      fun z hz hz' => erase_transfer he z z
        (ht.other z (fun h => hz (Subtype.ext h)) (fun h => hz' (Subtype.ext h)))⟩

omit [Fintype ι] in
theorem compressed_built (hb : D.Built) (ha : Active D T) : (compressed D hb ha).Built where
  first _ _ h := hb.first (congrArg Subtype.val h)
  second _ _ h := hb.second (congrArg Subtype.val h)
  separate i j h := hb.separate i j (congrArg Subtype.val h)
  pair i := by
    obtain ⟨x,y,hg⟩ := hb.pair i
    let a : Toss ι := fun _ => false
    let l : T := ⟨D.left i,(ha i).1⟩
    let r : T := ⟨D.right i,(ha i).2⟩
    refine ⟨reduced (D.run a) T l,reduced (D.run a) T r,⟨?_,?_⟩⟩
    · intro c
      change reduced (D.run c) T l = _
      split <;> apply erase_transfer (off_active D hb ha c a) <;>
        simp_all only [l,r,a,hg.left,hg.right,Bool.false_eq_true,ite_true,ite_false,
          Bool.not_eq_true]
    intro c
    change reduced (D.run c) T r = _
    split <;> apply erase_transfer (off_active D hb ha c a) <;>
      simp_all only [l,r,a,hg.left,hg.right,Bool.false_eq_true,ite_true,ite_false,
        Bool.not_eq_true]
  other z hl hr x y := by
    exact erase_transfer (off_active D hb ha x y) z z
      (hb.other z (fun i h => hl i (Subtype.ext h)) (fun i h => hr i (Subtype.ext h)) _ _)

end Mott.Wind.Resolvent
