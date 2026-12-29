module

public import Sweep.SampleCount

/-! # The sampled permutation detects connectivity in the full physical orbit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem order_same (hh : Order X τ f) (hx : Function.Injective X) (i j : Fin r) :
    f.SameCycle (X i) (X j) ↔ τ.SameCycle i j := by
  constructor
  · intro h
    have hm : ∃ a, τ.SameCycle i a ∧ Arc f (roots X) (X a) (X j) := by
      refine follow (A := fun z => ∃ a, τ.SameCycle i a ∧ Arc f (roots X) (X a) z)
        ⟨i,.rfl,.start (root_mem X i)⟩ h ?_
      rintro y ⟨a,ht,ha⟩
      by_cases hy : f y ∈ roots X
      · have he : Arrival f (roots X) (X a) (f y) := ⟨hy,by simpa using ha⟩
        rw [← (next_arrival _ (root_mem X a)).unique he,hh]
        exact ⟨_,Perm.sameCycle_apply_right.mpr ht,.start (root_mem _ _)⟩
      exact ⟨_,ht,ha.pass hy⟩
    obtain ⟨a,ht,ha⟩ := hm
    exact hx (ha.stop (root_mem X j)) ▸ ht
  intro h
  refine follow (A := fun a => f.SameCycle (X i) (X a)) .rfl h fun a ha => ?_
  rw [← hh]
  exact ha.trans (next_same _ _ _)

theorem same_map {α β : Type} [Finite α] {f : Perm α} {g : Perm β}
    (e : α ≃ β) (h : ∀ a, e (f a) = g (e a)) {a b : α} (hc : f.SameCycle a b) :
    g.SameCycle (e a) (e b) := by
  refine follow (A := fun z => g.SameCycle (e a) (e z)) .rfl hc fun z hz => ?_
  rw [h]; exact Perm.sameCycle_apply_right.mpr hz

theorem order_transfer {α : Type} [Finite α] (e : Fin r ≃ α)
    {Y : α → Fin p} {ρ : Perm α} (hh : Order (Y ∘ e) (e.symm.permCongr ρ) f)
    (hx : Function.Injective (Y ∘ e)) (a b : α) :
    f.SameCycle (Y a) (Y b) ↔ ρ.SameCycle a b := by
  have ht := order_same hh hx (e.symm a) (e.symm b)
  simp only [Function.comp_apply,apply_symm_apply] at ht
  rw [ht]
  constructor
  · intro h
    have hs := same_map (f := e.symm.permCongr ρ) (g := ρ) e
      (by intro i; simp [permCongr_apply]) h
    simpa only [apply_symm_apply] using hs
  exact same_map e.symm (by intro i; simp [permCongr_apply])

end Mott.Marks
