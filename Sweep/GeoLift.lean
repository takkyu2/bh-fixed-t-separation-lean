module

public import Sweep.GeoCost

/-! # Short lifted paths and changes of signed coordinate frame -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


abbrev Lift := ℤ × ℤ × ℤ

def vec : Dir → Lift := ![(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]

def invDir : Dir → Dir := ![1,0,3,2,5,4]

theorem vec_injective : Function.Injective vec := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

theorem vec_neg (d : Dir) : vec (invDir d) = -vec d := by fin_cases d <;> decide

theorem vec_ne (d : Dir) : vec d ≠ 0 := by fin_cases d <;> decide

def Small (b : ℤ) (x : Lift) : Prop := |x.1| ≤ b ∧ |x.2.1| ≤ b ∧ |x.2.2| ≤ b

theorem Small.mono {x : Lift} {a b : ℤ} (h : Small a x) (hab : a ≤ b) : Small b x :=
  ⟨h.1.trans hab,h.2.1.trans hab,h.2.2.trans hab⟩

theorem small_zero : Small 0 0 := by simp [Small]

theorem small_vec (d : Dir) : Small 1 (vec d) := by
  fin_cases d <;> norm_num [Small,vec]

theorem Small.add {x y : Lift} {a b : ℤ} (hx : Small a x) (hy : Small b y) :
    Small (a+b) (x+y) :=
  ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
    (abs_add_le _ _).trans (add_le_add hx.2.1 hy.2.1),
    (abs_add_le _ _).trans (add_le_add hx.2.2 hy.2.2)⟩

def rotate (d : Dir) (x : Lift) : Lift :=
  ![(x.1,x.2.1,x.2.2), (-x.1,x.2.1,x.2.2), (x.2.1,x.1,x.2.2),
    (x.2.1,-x.1,x.2.2), (x.2.1,x.2.2,x.1), (x.2.1,x.2.2,-x.1)] d

def rotation (d : Dir) : Lift →+ Lift where
  toFun := rotate d
  map_zero' := by fin_cases d <;> simp [rotate,Prod.ext_iff]
  map_add' x y := by fin_cases d <;> simp [rotate,Prod.ext_iff,add_comm]

theorem rotation_injective (d : Dir) : Function.Injective (rotation d) := by
  intro x y h
  change rotate d x = rotate d y at h
  fin_cases d <;> simp [rotate,Prod.ext_iff] at h ⊢ <;> tauto

theorem small_rotation {x : Lift} (d : Dir) {b : ℤ} (h : Small b x) :
    Small b (rotation d x) := by
  change Small b (rotate d x)
  fin_cases d <;> simp [Small,rotate] at h ⊢ <;> tauto

theorem rotation_vec (d u : Dir) :
    rotation d (vec (permute d u)) = vec u := by
  fin_cases d <;> fin_cases u <;> decide

theorem permute_self (d : Dir) : permute d d = 0 := by simp [permute]

theorem permute_onto (d : Dir) : Function.Surjective (permute d) := by
  apply Finite.surjective_of_injective
  intro i j h
  apply vec_injective
  rw [← rotation_vec d i,← rotation_vec d j,h]

def label (x : Lift) := (20000 + x.1 + 32*x.2.1 + 1024*x.2.2).toNat

theorem label_zero : label 0 = base := by decide

theorem label_add {x : Lift} (hx : Small 9 x) (d : Dir) :
    label (x + vec d) = move (label x) d := by
  simp only [Small,abs_le] at hx
  fin_cases d <;> norm_num [label,vec,move] <;> omega

theorem label_inj {x y : Lift} (hx : Small 9 x) (hy : Small 9 y) :
    label x = label y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  simp only [Small,abs_le,label,Prod.ext_iff] at *
  omega

theorem neighbor_label {x y : Lift} (hx : Small 8 x) (hy : Small 8 y) :
    nextTo (label x) (label y) = true ↔ ∃ d, y = x + vec d := by
  have he (d : Dir) : y = x + vec d ↔ label y = move (label x) d := by
    rw [← label_add (hx.mono (by decide)),label_inj (hy.mono (by decide))
      (hx.add (small_vec _))]
  simp_rw [he]
  simp only [nextTo,Bool.or_eq_true,beq_iff_eq,Fin.exists_fin_succ]
  norm_num [move]
  simp only [Small,abs_le,label] at *
  omega

end Sweep.Geo
