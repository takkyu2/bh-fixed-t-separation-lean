module

public import Sweep.VisitOrder

/-! # Exact prefix lengths for separated sampled labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem short_return (hj : 0 < l) (he : (f^l) x = x) : (orbit f x).card ≤ l := by
  let T := (range l).image fun k => (f^k) x
  have ht : orbit f x ⊆ T := by
    intro y hy
    refine follow (A := fun z => z ∈ T) (mem_image.mpr ⟨0,mem_range.mpr hj,rfl⟩)
      (mem_orbit.mp hy) ?_
    intro z hz
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hz
    rw [← Perm.mul_apply,← pow_succ']
    have hn := mem_range.mp hj'
    rcases eq_or_lt_of_le (show j+1 ≤ l by omega) with e|e
    · rw [e,he]; exact mem_image.mpr ⟨0,mem_range.mpr hj,rfl⟩
    exact mem_image.mpr ⟨_,mem_range.mpr e,rfl⟩
  exact (card_le_card ht).trans (card_image_le.trans_eq (card_range _))

section
variable {α : Type} {x : α} {f : Perm α} {P : Finset α}

theorem full_start (hx : x ∈ P) (h : Reach f P x n) : (start f P n x).card = n := by
  have hi (j l : ℕ) (hl : l < n) (hj : j < l) (he : (f^j) x = (f^l) x) : False := by
    have ht : (f^(l-j)) x = x := by
      apply (f^j).injective
      rw [← Perm.mul_apply,← pow_add,Nat.add_sub_of_le hj.le,← he]
    exact h (l-j) (by omega) (by omega) (ht.symm ▸ hx)
  have hp : Set.InjOn (fun j : ℕ => (f^j) x) ↑(range n) := by
    intro j hj l hl he
    rcases lt_trichotomy j l with e|e|e
    · exact (hi _ _ (mem_range.mp hl) e he).elim
    · exact e
    exact (hi _ _ (mem_range.mp hj) e he.symm).elim
  rw [start,filter_true_of_mem (fun j hj => h.shorter (mem_range.mp hj).le),
    card_image_of_injOn hp,card_range]

theorem start_bound (f : Perm α) (P : Finset α) (n : ℕ) (x : α) :
    (start f P n x).card ≤ n :=
  card_image_le.trans ((card_filter_le _ _).trans_eq (card_range _))

end

theorem start_orbit (hx : x ∈ P) : start f P n x ⊆ orbit f x :=
  fun _ ha => mem_orbit.mpr (has_arc hx ha).same

def Apart (X : Fin r → Fin p) (n : ℕ) (f : Wiring p) :=
  ∀ i j, i ≠ j → ¬ Short f n (X i) (X j)

theorem Apart.inj (ha : Apart X n f) : Function.Injective X :=
  fun i j h => Classical.byContradiction fun hn => ha i j hn ⟨0,Nat.zero_le _,h⟩

theorem Apart.reach (ha : Apart X n f) (hk : k ≤ n) :
    Reach f (roots X) (X i) k ↔ Long k f (X i) := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := orbit_round f (X i)
    by_contra hn
    exact h _ (Nat.succ_pos j) (hj.trans (le_of_not_gt hn)) (he.symm ▸ root_mem X i)
  intro h l hl he hh
  obtain ⟨j,_,hj⟩ := mem_image.mp hh
  rcases eq_or_ne i j with rfl|hn
  · exact (not_le.mpr h) ((short_return hl hj.symm).trans he)
  exact ha i j hn ⟨l,he.trans hk,hj.symm⟩

theorem Apart.same_long (ha : Apart X n f) (hn : i ≠ j) (hs : f.SameCycle (X i) (X j)) :
    Long n f (X i) := lt_of_not_ge (fun h => ha i j hn (orbit_short hs h))

end Mott.Marks
