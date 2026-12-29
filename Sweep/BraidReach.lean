module

public import Sweep.BraidMesh

/-! # The entire prefix ending at a crossing input is unchanged by the switch -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




omit [Fintype α] in
theorem reach_distinct (hx : x ∈ P) (h : Reach f P x k) (hi : l < k) :
    (f^l) x ≠ (f^k) x := by
  intro he
  have ht : (f^(k-l)) x = x := by
    apply (f^l).injective
    rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hi.le,← he]
  exact h _ (by omega : 0 < k-l) (by omega) (ht.symm ▸ hx)

omit [Fintype α] in
theorem reach_flip (he : FlipAt f g a b) (hx : x ∈ P) (ha : Reach f P x k)
    (ht : (f^k) x = a) (hb : Arc f P y b) (hn : x ≠ y) :
    Reach g P x k ∧ ∀ l ≤ k, (g^l) x = (f^l) x := by
  have ho : Off f g (fun z => z = a ∨ z = b) :=
    fun z hz => he.other z (fun h => hz (.inl h)) (fun h => hz (.inr h))
  have hh (l : ℕ) (hl : l ≤ k) : (g^l) x = (f^l) x := by
    refine same_until ho x fun j hj => ?_
    have h := hj.trans_le hl
    rintro (h'|h')
    · exact reach_distinct hx ha h (h'.trans ht.symm)
    have hz := (ha.shorter h.le).arc hx
    rw [h'] at hz
    exact hn (hz.unique hb)
  exact ⟨fun j hj ht' => by rw [hh _ ht']; exact ha j hj ht',hh⟩

omit [Fintype α] in
theorem start_flip (he : FlipAt f g a b) (hx : x ∈ P) (hy : y ∈ P)
    (ha : a ∈ Mott.Marks.start f P n x) (hb : b ∈ Mott.Marks.start f P n y) (hn : x ≠ y) :
    a ∈ Mott.Marks.start g P n x := by
  obtain ⟨k,hk,hr,ht⟩ := start_mem.mp ha
  obtain ⟨hg,hh⟩ := reach_flip he hx hr ht (has_arc hy hb) hn
  exact start_mem.mpr ⟨k,hk,hg,(hh _ le_rfl).trans ht⟩

def pathSum (f : Perm α) (q : α → ℝ) (x : α) (k : ℕ) :=
  ∑ i ∈ range (k+1), q ((f^i) x)

def signal (f : Perm α) (P : Finset α) (q : α → ℝ) :=
  out f (mesh f P) P q

theorem path_signal (hx : x ∈ P) (h : Reach f P x k) (q : α → ℝ) :
    signal f P q ((f^k) x) = pathSum f q x k := by
  have ht := mem_mesh.mpr (h.arc hx).live
  unfold signal
  rw [step ht,flag_one rfl,mul_one]
  induction k with
  | zero => simp [pathSum,cut,hx]
  | succ k ih =>
    have hn := h (k+1) (by omega) le_rfl
    rw [cut,ite_eq_right hn,entry,pow_succ',Perm.mul_apply,symm_apply_apply,
      step (mem_mesh.mpr ((h.shorter k.le_succ).arc hx).live),flag_one rfl,mul_one,
      ih (h.shorter k.le_succ) (mem_mesh.mpr ((h.shorter k.le_succ).arc hx).live)]
    rw [pathSum,pathSum,sum_range_succ _ (k+1),pow_succ',Perm.mul_apply]

end Mott.Wind.Resolvent
