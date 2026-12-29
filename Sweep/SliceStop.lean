module

public import Sweep.SliceWeak

/-! # A finite chain of larger observation windows suffices -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


theorem finite_steps {F : Filter Ω} (q : ℕ → Ω → ℝ) (C : Ω → Prop)
    {d : ℝ} (hd : 0 < d) (hb : ∀ j, ∀ᶠ x in F, q j x ∈ Set.Icc 0 b)
    (h : ∀ j, ∃ k, ∀ᶠ x in F, q k x - q j x ≤ d → C x) :
    ∀ᶠ x in F, C x := by
  have hh (m : ℕ) : ∃ j, ∀ᶠ x in F, ¬ C x → m*d ≤ q j x := by
    induction m with
    | zero =>
      refine ⟨0,?_⟩
      filter_upwards [hb 0] with x hx _
      simpa using hx.1
    | succ m ih =>
      obtain ⟨j,hj⟩ := ih
      obtain ⟨k,hk⟩ := h j
      refine ⟨k,?_⟩
      filter_upwards [hj,hk] with x hx he hn
      have ha := lt_of_not_ge (mt he hn)
      push_cast
      linarith only [hx hn,ha]
  obtain ⟨m,hm⟩ := exists_nat_gt (b/d)
  have ht := (div_lt_iff₀ hd).mp hm
  obtain ⟨j,hj⟩ := hh m
  filter_upwards [hb j,hj] with x hx he
  exact of_not_not fun hn => ht.not_ge ((he hn).trans hx.2)

end Mott.Weighted
