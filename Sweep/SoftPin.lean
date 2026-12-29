module

public import Sweep.PinSigned
public import Sweep.PinSpray

/-! # A pin at the arrival cannot affect the incoming response -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


open Spray

variable (S : Spray α)

theorem coeff_next (f : Perm α) (P B : Finset α) (x z : α) :
    coeff f B (insert z P) x (f.symm z) = coeff f B P x (f.symm z) := by
  by_cases hx : x = z
  · subst x
    simp only [coeff,insert_idem]
  by_cases hp : z ∈ insert x P
  · have hm : z ∈ P := (mem_insert.mp hp).resolve_left (Ne.symm hx)
    rw [insert_eq_of_mem hm]
  by_cases hs : f.SameCycle x z
  · have hm : z ∈ mesh f (insert x P) := mem_mesh.mpr ⟨x,mem_insert_self _ _,hs⟩
    have ht : colour f (insert z (insert x P)) {x} ∅ (f.symm z) =
        colour f (insert x P) {x} ∅ (f.symm z) := by
      rw [change_pin (fun _ => mem_insert) hp,flag_zero (not_not.mpr (mem_mesh.mp hm)),mul_zero,add_zero]
    have he (U : Finset α) : colour f U {x} ∅ (f.symm z) = sent f U {x} (f.symm z) := by
      simp [colour,sent,flag]
    rw [he,he] at ht
    rw [coeff,coeff,insert_comm x z,add_live hm,ht]
  have he (U : Finset α) : sent f U {x} (f.symm z) = 0 := by
    unfold sent
    apply flag_zero
    rintro ⟨a,ha,h⟩
    rw [mem_singleton.mp ha] at h
    exact hs (Perm.sameCycle_symm_apply_right.mp h.same)
  simp [coeff,he]

theorem entry_next (f : Perm α) (P B : Finset α) (q : α → ℝ) (z : α) :
    entry f B (insert z P) q z = entry f B P q z := by
  simp only [entry,out,coeff_next]

theorem average_next (f : Perm α) (B : Finset α) (q : α → ℝ) (z : α) :
    (S.law.eval fun y => cut (marks y) (entry f B (marks y) q) z) =
      (1 - S.p z) * S.law.eval (fun y => entry f B (marks y) q z) := by
  rw [← S.resample z,← S.resample z (fun y => entry f B (marks y) q z),← Weighted.eval_mul]
  refine S.law.eval_congr fun y _ => ?_
  have he : marks (setBit z true y) = insert z (marks (setBit z false y)) := by
    ext u; rw [mem_insert]; exact two z y u
  have hz : z ∉ marks (setBit z false y) := by simp [setBit]
  simp only [both,he,cut,mem_insert_self,↓reduceIte,hz,entry_next]
  ring

end Mott.Wind.Resolvent
