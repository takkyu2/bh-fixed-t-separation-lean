module

public import Sweep.PinCover

/-! # Injection at an extra marked port and the killed one-step identity -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


/-- Input x receives one unit if the last newly marked port was y, and
the new mark leaves exactly B. The formula also counts an extra free loop. -/
def coeff (f : Perm α) (B P : Finset α) (y z : α) : ℝ :=
  flag (mesh f (insert y P) = B) * sent f (insert y P) {y} z

def out (f : Perm α) (B P : Finset α) (q : α → ℝ) (z : α) :=
  ∑ y ∈ B, q y * coeff f B P y z

def entry (f : Perm α) (B P : Finset α) (q : α → ℝ) (z : α) :=
  out f B P q (f.symm z)

def cut (P : Finset α) (h : α → ℝ) (z : α) := if z ∈ P then 0 else h z

theorem insert_hit (hz : z ∉ P) :
    sent f (insert z P) {z} (f.symm z) = flag (z ∉ mesh f P) := by
  have hh : nextPin f (insert z P) z = z ↔ z ∉ mesh f P := by
    have hd : Disjoint ({z} : Finset α) P := disjoint_singleton_left.mpr hz
    simpa [singleton_union] using (avoids_iff (f := f) hd).symm
  unfold sent
  refine congrArg flag (propext ?_)
  rw [← hh]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [mem_singleton.mp hi] at h
    have hm : z ∈ insert z P := mem_insert_self _ _
    exact (next_arrival f hm).unique ⟨hm,h⟩
  intro he
  have h := (next_arrival f (mem_insert_self z P)).2
  rw [he] at h
  exact ⟨_,mem_singleton_self z,h⟩

theorem extra (hz : z ∈ B) (f : Perm α) (P : Finset α) :
    coeff f B P z z =
    cut P (fun u => coeff f B P z (f.symm u)) z + flag (mesh f P = B) := by
  rw [coeff,sent_pin (mem_insert_self _ _),flag_one (mem_singleton_self _),mul_one,cut]
  by_cases hp : z ∈ P
  · rw [ite_eq_left hp,zero_add,insert_eq_of_mem hp]
  rw [ite_eq_right hp,coeff,insert_hit hp]
  by_cases hm : z ∈ mesh f P
  · rw [add_live hm,flag_zero (not_not.mpr hm),mul_zero,zero_add]
  have hn : mesh f P ≠ B := fun h => hm (h.symm ▸ hz)
  rw [flag_one hm,mul_one,flag_zero hn,add_zero]

theorem other (hy : y ≠ z) (f : Perm α) (P B : Finset α) :
    coeff f B P y z = cut P (fun u => coeff f B P y (f.symm u)) z := by
  unfold cut coeff
  by_cases hp : z ∈ P
  · rw [ite_eq_left hp,sent_pin (mem_insert_of_mem hp),flag_zero (mt mem_singleton.mp hy.symm),mul_zero]
  have hn : z ∉ insert y P := by simp [hp,Ne.symm hy]
  rw [ite_eq_right hp,← relay hn f {y},received]

theorem step (hz : z ∈ B) (f : Perm α) (P : Finset α) (q : α → ℝ) :
    out f B P q z = cut P (entry f B P q) z + q z * flag (mesh f P = B) := by
  have hc : cut P (entry f B P q) z =
      ∑ y ∈ B, q y * cut P (fun u => coeff f B P y (f.symm u)) z := by
    by_cases hp : z ∈ P <;> simp [cut,hp,entry,out]
  rw [hc,out,← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single_of_mem z hz]
  · rw [extra hz,mul_add]; ring
  intro y _ hy
  rw [other hy,sub_self]

theorem out_closed (hx : x ∈ B) (hn : f x ∉ B) (P : Finset α) (q : α → ℝ) (z : α) :
    out f B P q z = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have he : mesh f (insert y P) ≠ B := fun h => hn ((closed h x).mpr hx)
  rw [coeff,flag_zero he,zero_mul,mul_zero]

end Mott.Wind.Resolvent
