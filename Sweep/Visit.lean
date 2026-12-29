module

public import Mott.Pins
public import Mott.StationaryTest

/-! # A first visit cannot be erased by a switch encountered later -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {α : Type} {f g h : Perm α} {i j x y : α} {A B : α → Prop} {n : ℕ}


variable {P : Finset α}

def Reach (f : Perm α) (P : Finset α) (x : α) (k : ℕ) :=
  ∀ j, 0 < j → j ≤ k → (f^j) x ∉ P

theorem Reach.shorter {j k : ℕ} (h : Reach f P x k) (hj : j ≤ k) :
    Reach f P x j := fun t ht h' => h t ht (h'.trans hj)

def Visit (f : Perm α) (P S : Finset α) (n : ℕ) (A : α → Prop) :=
  ∃ x ∈ S, ∃ k < n, Reach f P x k ∧ A ((f^k) x)

def Off (f g : Perm α) (A : α → Prop) := ∀ x, ¬ A x → g x = f x

theorem same_until (hg : Off f g A) (x : α) {l : ℕ}
    (ha : ∀ j < l, ¬ A ((f^j) x)) : (g^l) x = (f^l) x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ',pow_succ' f,Perm.mul_apply,Perm.mul_apply,ih (fun j hj => ha j (by omega)),
      hg _ (ha _ (by omega))]

theorem carry {S : Finset α} (hg : Off f g A) {k : ℕ} (hb : Reach f P x k)
    (hx : x ∈ S) (hn : ¬ Visit f P S k A) :
    Reach g P x k ∧ (g^k) x = (f^k) x := by
  have he (j) (hj : j ≤ k) : (g^j) x = (f^j) x :=
    same_until hg x fun l hl ha =>
      hn ⟨x,hx,l,hl.trans_le hj,hb.shorter (hl.le.trans hj),ha⟩
  refine ⟨fun j h h' => ?_,he _ le_rfl⟩
  rw [he _ h']
  exact hb _ h h'

theorem earlier {S : Finset α} (hg : Off f g A)
    (hb : Visit f P S (n+1) B) (hn : ¬Visit g P S (n+1) B) : Visit f P S n A := by
  obtain ⟨x,hx,k,hk,hb,h⟩ := hb
  by_contra hh
  obtain ⟨hr,he⟩ := carry hg hb hx (fun ⟨y,hy,t,ht,ha⟩ => hh ⟨y,hy,t,by omega,ha⟩)
  exact hn ⟨x,hx,k,hk,hr,by rw [he]; exact h⟩

theorem Visit.transfer {S : Finset α} (hb : Visit f P S n B) (hg : Off f g A)
    (hn : ¬Visit f P S n A) : Visit g P S n B := by
  obtain ⟨x,hx,k,hk,hr,h⟩ := hb
  obtain ⟨hr',he⟩ := carry hg hr hx (fun ⟨y,hy,t,ht,ha⟩ => hn ⟨y,hy,t,ht.trans hk,ha⟩)
  exact ⟨x,hx,k,hk,hr',by rw [he]; exact h⟩

theorem no_visit {S : Finset α} (hg : Off f g A) (hn : ¬Visit f P S n A)
    (B : α → Prop) : Visit g P S n B ↔ Visit f P S n B := by
  have h' : Off g f A := fun x hx => (hg x hx).symm
  refine ⟨fun hb => hb.transfer h' ?_, fun hb => hb.transfer hg hn⟩
  clear hb B
  induction n with
  | zero => simp [Visit]
  | succ n ih =>
    exact fun ha => ih (fun ⟨x,hx,l,hl,hr⟩ => hn ⟨x,hx,l,by omega,hr⟩) (earlier h' ha hn)

theorem disjoint_changes {S : Finset α} (hg : Off f g A) (hh : Off f h B) :
    (Visit h P S n A ↔ Visit f P S n A) ∨ (Visit g P S n B ↔ Visit f P S n B) := by
  by_cases ha : Visit f P S n A
  swap; · exact .inr (no_visit hg ha B)
  by_cases hb : Visit f P S n B
  swap; · exact .inl (no_visit hh hb A)
  by_contra hn
  rw [not_or] at hn
  have hn₁ : ¬ Visit h P S n A := fun h => hn.1 (iff_of_true h ha)
  have hn₂ : ¬ Visit g P S n B := fun h => hn.2 (iff_of_true h hb)
  clear hn
  have descent (k : ℕ) (hk : k ≤ n) (h' : Visit f P S k A ∨ Visit f P S k B) : False := by
    induction k with
    | zero => simp [Visit] at h'
    | succ k ih =>
      refine ih (by omega) ?_
      rcases h' with h'|h'
      · exact .inr (earlier hh h' fun ⟨x,hx,t,ht,he⟩ => hn₁ ⟨x,hx,t,ht.trans_le hk,he⟩)
      exact .inl (earlier hg h' fun ⟨x,hx,t,ht,he⟩ => hn₂ ⟨x,hx,t,ht.trans_le hk,he⟩)
  exact descent n le_rfl (.inl ha)

theorem orthogonal {S : Finset α} (hg : Off f g A) (hh : Off f h B) :
    (flag (Visit h P S n A) - flag (Visit f P S n A)) *
      (flag (Visit g P S n B) - flag (Visit f P S n B)) = 0 := by
  rcases disjoint_changes (P := P) (S := S) (n := n) hg hh with he|he <;>
    rw [propext he,sub_self] <;> simp

def start (f : Perm α) (P : Finset α) (n : ℕ) (x : α) : Finset α :=
  ((range n).filter (Reach f P x)).image fun k => (f^k) x

theorem from_one (A : α → Prop) :
    Visit f P {x} n A ↔ ∃ z ∈ start f P n x, A z := by
  simp only [Visit,mem_singleton,exists_eq_left,start,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨k,hk,hr,h⟩
    exact ⟨_,⟨k,⟨hk,hr⟩,rfl⟩,h⟩
  rintro ⟨_,⟨k,⟨hk,hr⟩,rfl⟩,h⟩
  exact ⟨k,hk,hr,h⟩

theorem both_flags [DecidableEq α] (A : α → Prop) :
    flag (Visit f P {x} n A) * flag (Visit f P {y} n A) =
      flag (Visit f P {x} n A) + flag (Visit f P {y} n A) - flag (Visit f P {x,y} n A) := by
  have he : Visit f P {x,y} n A ↔ Visit f P {x} n A ∨ Visit f P {y} n A := by simp [Visit]
  by_cases ha : Visit f P {x} n A <;> by_cases hb : Visit f P {y} n A <;> simp [he,flag,ha,hb]

end Mott.Marks
