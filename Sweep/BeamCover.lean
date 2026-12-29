module

public import Sweep.BeamWalk

/-! # A sufficient event for reading untruncated differences at a chosen center -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}


def reach (b h : ℕ) := 9*b+h+2
def travel (b h : ℕ) (δ : ℝ) := ((9*b:ℕ)+1:ℝ)*(spanSize h*(2*δ))

namespace Canvas
variable (D : Canvas L)

def groupAt (u : Site L) := univ.filter (fun x => D.s x = D.o + u)
def clean (r : Site L → ℕ) (u : Site L) (b h : ℕ) (δ T : ℝ) :=
  (∀ v, separation u v ≤ 9*b → r (D.o+v) + #(D.groupAt v) ≤ h) ∧
    ∀ v, separation u v ≤ reach b h →
      D.spread v + |D.F v| ≤ T ∧ D.localCost T v ≤ δ^2

omit [NeZero b] in
theorem clean_size (ha : D.clean r u b h δ T) {x : D.X}
    (hx : separation (D.o+u) (D.s x) ≤ reach b h) : |D.V x| ≤ T := by
  let v := D.s x - D.o
  have hv : D.o + v = D.s x := add_sub_cancel _ _
  have hh := (ha.2 v ((distance_plus u v D.o).symm.trans_le (by rwa [hv]))).1
  have h₁ := abs_sub_le (D.V x) (D.F v) 0
  rw [sub_zero,sub_zero] at h₁
  refine h₁.trans (le_trans ?_ hh)
  exact add_le_add (single_le_sum (f:=fun z => |D.V z - D.F v|)
    (fun _ _ => abs_nonneg _) (mem_filter.mpr ⟨mem_univ x,hv.symm⟩)) le_rfl

omit [NeZero b] in
theorem walk_slot (ha : D.sound) (hr : routes D.K D.s r)
    (hd : 0 ≤ δ) (hh : D.clean r u b h δ T)
    {x y : D.X} (hx : nearest D.s (D.o+u) x)
    (hy : separation (D.o+u) (D.s y) ≤ 9*b) :
    |D.V y-D.V x| ≤ travel b h δ := by
  have h₁ (w : Site L) (hw : separation (D.o+u) w ≤ 9*b) : r w ≤ h := by
    obtain ⟨v,rfl⟩ := show ∃ v, w = D.o+v from ⟨w-D.o,(add_sub_cancel _ _).symm⟩
    exact (Nat.le_add_right _ _).trans (hh.1 _ ((distance_plus u v D.o).symm.trans_le hw))
  have h₂ (w : Site L) (hw : separation (D.o+u) w ≤ reach b h) :
      clippedCost D.K D.s T D.V w ≤ δ^2 := by
    obtain ⟨v,rfl⟩ := show ∃ v, w = D.o+v from ⟨w-D.o,(add_sub_cancel _ _).symm⟩
    exact (hh.2 _ ((distance_plus u v D.o).symm.trans_le hw)).2
  obtain ⟨m,hm,⟨z,hz⟩,_⟩ := (hr (D.o+u)).2.2.2
  have ht := (hx z).trans (hz.trans (hm.trans (h₁ _ (by simp))))
  have he := hr.diameter ha.1 ha.2.1.1 h₁ hd
    (U:=fun y => clipAt T (D.V y)) h₂ hx
    (show nearest D.s (D.s y) y from fun _ => by simp) ((sep_symm _ _).trans_le hy) le_rfl
  rw [clip_same (D.clean_size hh (x:=y) (by unfold reach; omega)),
    clip_same (D.clean_size hh (x:=x) (by unfold reach; omega))] at he
  exact he

end Canvas

end Mott.Spatial
