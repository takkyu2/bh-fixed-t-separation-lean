module

public import Sweep.CoreMean

/-! # Transport of first-return counts and stratified samples across a time cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [DecidableEq α] {f g a : Perm α} {P T : Finset α} {x y : α}

theorem Arc.move (h : Arc f P x y) (he : ∀ z, a (f z) = g (a z)) :
    Arc g (P.image a) (a x) (a y) := by
  induction h with
  | start hx => exact .start (mem_image_of_mem _ hx)
  | pass _ hn ih =>
    rw [he]
    exact ih.pass (by rw [← he]; simpa only [mem_image_of_mem,mem_image,a.injective.eq_iff,
      exists_eq_right] using hn)

variable [Finite α]

theorem next_move (hx : x ∈ P) (he : ∀ z, a (f z) = g (a z)) :
    nextPin g (P.image a) (a x) = a (nextPin f P x) := by
  apply (next_arrival _ (mem_image_of_mem a hx)).unique
  have h := next_arrival f hx
  refine ⟨mem_image_of_mem _ h.1,?_⟩
  have ee (v) : g.symm (a v) = a (f.symm v) := by
    apply g.injective
    rw [← he,apply_symm_apply,apply_symm_apply]
  rw [ee]
  exact h.2.move he

theorem returns_move (ht : T ⊆ P) (he : ∀ z, a (f z) = g (a z)) :
    (returns g (P.image a) (T.image a) : ℝ) = returns f P T := by
  rw [returns_eq,returns_eq,sum_image a.injective.injOn]
  refine sum_congr rfl fun i hi => ?_
  rw [next_move (ht hi) he]
  simp only [mem_image,a.injective.eq_iff,exists_eq_right]

theorem returns_reverse (ht : T ⊆ P) :
    (returns f⁻¹ P T : ℝ) = returns f P T := by
  rw [returns_eq,returns_in _ ht]
  exact sum_congr rfl fun i hi => (received_pin (ht hi) f T).symm

theorem returns_turn (ht : T ⊆ P) (he : ∀ z, a (f⁻¹ z) = g (a z)) :
    (returns f P T : ℝ) = returns g (P.image a) (T.image a) := by
  rw [returns_move ht he,returns_reverse ht]

namespace Strata
variable {S U V ι : Type} [Fintype U] [Fintype V]
  {A : ι → Weighted S} {x : ι × V → U → S} {ok : S → Prop}

def permuted (x : ι × V → U → S) (ρ : ι → U → Perm V) (w : ι × V) (u : U) :=
  x (w.1,ρ w.1 u w.2) u

theorem permute (h : Strata A x) (ρ : ι → U → Perm V) :
    Strata A (permuted x ρ) where
  inj := by
    rintro ⟨i,v⟩ u ⟨i',v'⟩ u' he
    obtain ⟨hi,rfl⟩ := h.inj _ _ _ _ he
    have hi' : i = i' := congrArg Prod.fst hi
    subst i'
    exact ⟨Prod.ext rfl ((ρ i u).injective (congrArg Prod.snd hi)),rfl⟩
  cover i f := by
    rw [h.cover,Weighted.eval_swap,Weighted.eval_swap (unif V) (unif U)
      (fun v u => f (permuted x ρ (i,v) u))]
    apply (unif U).eval_congr
    intro u _
    simp only [unif_eval,permuted]
    exact congrArg (· / (Fintype.card V:ℝ)) ((ρ i u).sum_comp univ
      (fun v => f (x (i,v) u)) (fun _ _ => mem_univ _)).symm

theorem reindex (h : Strata A x) (ρ : ι → U → Perm V) (ok : S → Prop) :
    ∃ good : S → Prop, (∀ w u, good (permuted x ρ w u) ↔ ok (x w u)) ∧
      ∀ s, good s → ∃ w u, ok (x w u) ∧ s = permuted x ρ w u := by
  refine ⟨fun s => ∃ w u, ok (x w u) ∧ s = permuted x ρ w u,?_,fun _ hh => hh⟩
  intro w u
  refine ⟨?_,fun ht => ⟨_,_,ht,rfl⟩⟩
  rintro ⟨w',u',ht,he⟩
  obtain ⟨rfl,rfl⟩ := (h.permute ρ).inj _ _ _ _ he
  exact ht

variable [Fintype ι]
theorem discarded_eq {y : ι × V → U → S} (h : Strata A x) (g : Strata A y)
    {good : S → Prop} (he : ∀ w u, good (y w u) ↔ ok (x w u)) :
    discarded A good = discarded A ok := by
  unfold discarded
  refine (unif ι).eval_congr fun i _ => ?_
  rw [g.cover,h.cover (i := i) (f := fun s => flag (¬ok s))]
  simp only [he]

end Strata
end Mott

