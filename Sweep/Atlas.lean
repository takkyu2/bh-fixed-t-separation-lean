module

public import Sweep.SpotValue

/-! # An origin-preserving map of relative coordinates between periodic boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch Book Scene Scene.Trial
open scoped Fin.NatCast
variable {L M R b k j : ℕ} [NeZero L] [NeZero M] [NeZero b]
  {hl : width R ≤ L} {hm : width R ≤ M} {x y u v : Site L} {a w : Site M}


def mirror (hl : width R ≤ L) (hm : width R ≤ M) (x : Site L) : Site M :=
  if h : separation 0 x ≤ R then (street_at hl hm 0 h).choose else 0

theorem mirror_mem (hl : width R ≤ L) (hm : width R ≤ M) (hx : separation 0 x ≤ R) :
    street hl hm 0 0 x (mirror hl hm x) := by
  rw [mirror,dite_eq_left hx]
  exact (street_at hl hm 0 hx).choose_spec

theorem mirror_length (hl : width R ≤ L) (hm : width R ≤ M) (hx : separation 0 x ≤ R) :
    separation 0 (mirror hl hm x) = separation 0 x :=
  (street_dist (mirror_mem hl hm hx)).symm

theorem mirror_eq (h : street hl hm u a (u+x) (a+w)) : mirror hl hm x = w := by
  obtain ⟨z,hx,hw⟩ := h
  rw [← point_add,add_right_inj] at hx hw
  have he := mirror_mem hl hm (x:=x) (by rw [← hx]; exact point_bound _ _ _)
  obtain ⟨l,hl',hl''⟩ := he
  have hh := point_inj hl 0 (hl'.trans hx.symm)
  rwa [← hl'',hh]

theorem mirror_street (hl : width R ≤ L) (hm : width R ≤ M) (u : Site L) (a : Site M)
    (hx : separation 0 x ≤ R) : street hl hm u a (u+x) (a+mirror hl hm x) := by
  obtain ⟨z,hz,hz'⟩ := mirror_mem hl hm hx
  exact ⟨z,by rw [← point_add,hz],by rw [← point_add,hz']⟩

theorem mirror_zero (hl : width R ≤ L) (hm : width R ≤ M) : mirror hl hm 0 = 0 := by
  rw [← sep_zero_iff,sep_symm,mirror_length hl hm (by simp),sep_self]

theorem mirror_back (hl : width R ≤ L) (hm : width R ≤ M) (hx : separation 0 x ≤ R) :
    mirror hm hl (mirror hl hm x) = x := by
  refine mirror_eq (u:=0) (a:=0) ?_
  obtain ⟨z,hz,hz'⟩ := mirror_mem hl hm hx
  rw [zero_add,zero_add]
  exact ⟨z,hz',hz⟩

theorem mirror_self (hl : width R ≤ L) (hx : separation 0 x ≤ R) :
    mirror hl hl x = x := by
  obtain ⟨z,hz,hz'⟩ := mirror_mem hl hl hx
  exact hz'.symm.trans hz

end Mott.Spatial
