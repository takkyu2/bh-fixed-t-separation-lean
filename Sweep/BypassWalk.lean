module

public import Sweep.BypassSites

/-! # Connecting safe sites via a coordinate held fixed on each leg -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {L R r H W K : ℕ} [NeZero L] {v o a b z : Site L} {i j : Axis}


omit [NeZero L] in
theorem far_axis (h : 3*H < separation z a) : ∃ i, H < ringSep (z i) (a i) := by
  by_contra! hn
  apply h.not_ge
  have hh := sum_le_sum (s := univ) fun i _ => hn i
  rwa [sum_const,card_univ,show Fintype.card Axis = 3 from Fintype.card_fin 3,smul_eq_mul] at hh

theorem line_eq {f : Site L → ℝ} {y : Site L}
    (hx : ∀ t : Site L, (∀ i, z i = y i → t i = z i) → farBoth a b H t)
    (hz : separation o y + separation z y ≤ K)
    (he : ∀ x y, farBoth a b H x → farBoth a b H y →
      separation o x ≤ K → separation o y ≤ K → separation x y ≤ 1 → f x = f y) :
    f z = f y := by
  induction z using WellFounded.induction (measure (fun t => separation t y)).wf with
  | h z ih =>
    by_cases hn : z = y
    · rw [hn]
    obtain ⟨e,hs,hd,hg⟩ := step_toward hn
    have hv : separation z (dst e) ≤ 1 := by
      rw [← hs]
      rcases e with ⟨x,i,_|_⟩ <;> simp only [src,dst,↓reduceIte,Bool.false_eq_true]
      · rw [sep_symm]
        simpa using (ahead_sep x x i).2
      simpa using (ahead_sep x x i).2
    have h₁ (t : Site L) (ht : separation t y ≤ separation z y) : separation o t ≤ K := by
      have := sep_triangle o y t
      rw [sep_symm y t] at this
      omega
    refine (he _ _ (hx _ (fun _ _ => rfl)) (hx _ hg) (h₁ z le_rfl)
      (h₁ _ (by omega)) hv).trans (ih (dst e) (show separation (dst e) y < separation z y by omega)
      (fun t ht => hx t fun i hi => ?_) (by omega))
    exact (ht i ((hg i hi).trans hi)).trans (hg i hi)

theorem bypass_eq {f : Site L → ℝ}
    (hv : vacant a b H v) (hz : farBoth a b (3*H) z)
    (h₁ : separation o v ≤ W) (h₂ : separation o z ≤ W)
    (he : ∀ x y, farBoth a b H x → farBoth a b H y →
      separation o x ≤ 5*W → separation o y ≤ 5*W → separation x y ≤ 1 → f x = f y) :
    f z = f v := by
  obtain ⟨i,hi⟩ := far_axis hz.1
  obtain ⟨j,hj⟩ := far_axis hz.2
  obtain ⟨l,hl,hl'⟩ : ∃ l : Axis, i ≠ l ∧ j ≠ l := by
    exact (by decide : ∀ i j : Axis, ∃ l, i ≠ l ∧ j ≠ l) i j
  let y := Function.update z l (v l)
  have h₃ : separation o y ≤ 2*W := by
    have ht := sep_change z o y l (fun t ht => Function.update_of_ne ht _ _)
    have hu := Chime.ring_le v o l
    rw [show y l = v l from Function.update_self ..,sep_symm y,sep_symm z] at ht
    rw [sep_symm] at hu
    omega
  have h₄ : separation z y ≤ 3*W := by
    have hh := sep_triangle z o y
    rw [sep_symm z o] at hh; omega
  have h₅ : separation y v ≤ 3*W := by
    have hh := sep_triangle y o v
    rw [sep_symm y o] at hh; omega
  refine (line_eq (y := y) ?_ (by omega) he).trans (line_eq ?_ (by omega) he)
  · intro t ht
    refine ⟨lt_of_lt_of_le ?_ (Chime.ring_le _ _ i),lt_of_lt_of_le ?_ (Chime.ring_le _ _ j)⟩
    · rwa [ht i (by simp [y,hl])]
    rwa [ht j (by simp [y,hl'])]
  intro t ht
  have hu : t l = v l := (ht l (by simp [y])).trans (Function.update_self ..)
  refine ⟨lt_of_lt_of_le ?_ (Chime.ring_le _ _ l),lt_of_lt_of_le ?_ (Chime.ring_le _ _ l)⟩
  · rw [hu]; exact (hv l).1
  rw [hu]; exact (hv l).2

end Mott.Wind.Resolvent
