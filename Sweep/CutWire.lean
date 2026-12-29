module

public import Sweep.LivePower

/-! # Erasing deterministic uncharged vertices between active inputs -/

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

theorem return_mem (f : Perm α) (T : Finset α) (x : α) : nextPin f T x ∈ T ↔ x ∈ T := by
  by_cases hx : x ∈ T
  · exact iff_of_true (next_mem f hx) hx
  change nextAt f T x ∈ T ↔ _
  rw [nextAt,dite_eq_right hx]

def reduced (f : Perm α) (T : Finset α) : Perm T :=
  (nextPin f T).subtypePerm (return_mem f T)

@[simp] theorem reduced_val (f : Perm α) (T : Finset α) (z : T) :
    (reduced f T z).val = nextPin f T z := rfl

omit [Fintype α] in
theorem erase_step (he : ∀ z ∉ T, f z = g z) (h : f x = g y)
    (hy : y ∈ T) (ha : Arc f T x a) :
    ∃ b, Arc g T y b ∧ f a = g b := by
  induction ha with
  | start => exact ⟨y,.start hy,h⟩
  | @pass z _ hn ih =>
    obtain ⟨b,hb,hh⟩ := ih
    rw [hh] at hn ⊢
    exact ⟨g b,hb.pass hn,he _ hn⟩

theorem erase_transfer (he : ∀ z ∉ T, f z = g z) (x y : T) (h : f x = g y) :
    reduced f T x = reduced g T y := by
  apply Subtype.ext
  obtain ⟨hx,ha⟩ := next_arrival f x.property
  obtain ⟨b,hb,hh⟩ := erase_step he h y.property ha
  rw [Equiv.apply_symm_apply] at hh
  have hm : Arrival g T y (nextPin f T x) :=
    ⟨hx,by rw [hh,Equiv.symm_apply_apply]; exact hb⟩
  exact hm.unique (next_arrival _ y.property)

def Active (T : Finset α) := ∀ i, D.left i ∈ T ∧ D.right i ∈ T

omit [Fintype α] [Fintype ι] in
theorem off_active (hb : D.Built) (ha : Active D T) (a b : Toss ι) :
    ∀ z ∉ T, D.run a z = D.run b z :=
  fun z hz => hb.other z (fun i h => hz (h.symm ▸ (ha i).1))
    (fun i h => hz (h.symm ▸ (ha i).2)) a b

end Mott.Wind.Resolvent
