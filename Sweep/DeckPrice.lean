module

public import Sweep.DeckScreen

/-! # Row, column and variation estimates for a single time strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

def coverOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :=
  (nearby 1 s).biUnion (D.linksOn A H ℓ.B)

def majorantOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (j : B.Mark) : ℝ :=
  if j ∈ D.coverOn A ℓ s then fixedPrice ℓ else 0

omit [NeZero L] in
theorem row_majorant_nn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) (j : B.Mark) :
    0 ≤ D.majorantOn A ℓ s j := by unfold majorantOn; split <;> positivity

theorem row_majorant_upper (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L)
    (ht : separation s t ≤ 1) (U : Finset (Port p n m)) (j : B.Mark) :
    |D.coeffOn A ℓ s t U j| ≤ D.majorantOn A ℓ s j := by
  have hb := D.row_coeff_box A ℓ s t U
  unfold majorantOn
  split
  next => exact hb.1 j
  next hn =>
    suffices he : j ∉ D.linksOn A H ℓ.B s ∪ D.linksOn A H ℓ.B t by rw [hb.2 j he,abs_zero]
    intro hj
    apply hn
    rcases mem_union.mp hj with h|h
    · exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,by simp⟩,h⟩
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,by omega⟩,h⟩

theorem row_total (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :
    ∑ j, D.majorantOn A ℓ s j ≤ rowPrice ℓ := by
  have hh : ((D.coverOn A ℓ s).card : ℝ) ≤ vicinityVolume 1 * (vicinityVolume H * ℓ.B) :=
    (Cert.union_size (nearby 1 s) _ (D.row_links_size A H ℓ.B)).trans
      (mul_le_mul_of_nonneg_right (nearby_le _ _) (by unfold vicinityVolume; positivity))
  have he := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (fixedPrice ℓ))
  simpa [rowPrice,majorantOn] using he

theorem row_column_le (A : Deck B N M l₀) (ℓ : Layout H) (j : B.Mark) :
    ∑ s, D.majorantOn A ℓ s j ≤ columnPrice ℓ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (vicinity_size (H+1) (B.path j).y)
    (Nat.cast_nonneg (fixedPrice ℓ)))
  rw [sum_mul]
  refine sum_le_sum fun s _ => ?_
  unfold majorantOn
  split
  next h =>
    obtain ⟨t,ht,hj⟩ := mem_biUnion.mp h
    have he := (sep_triangle _ _ _).trans (Nat.add_le_add (mem_filter.mp ht).2 (D.link_slot hj).2)
    rw [vicinity_one (by omega : separation s (B.path j).y ≤ 16*(H+1)),one_mul]
  exact mul_nonneg (vicinity_pos _ _ _) (Nat.cast_nonneg _)

theorem row_coeff_shift (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L) (ht : separation s t ≤ 1)
    (U Z : Finset (Port p n m)) :
    ∑ j, |D.coeffOn A ℓ s t U j - D.coeffOn A ℓ s t Z j| ≤ 2 * rowPrice ℓ := by
  calc
    _ ≤ ∑ j, (D.majorantOn A ℓ s j + D.majorantOn A ℓ s j) := by
      refine sum_le_sum fun j _ => (abs_sub _ _).trans ?_
      exact add_le_add (D.row_majorant_upper A ℓ s t ht U j) (D.row_majorant_upper A ℓ s t ht Z j)
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      exact add_le_add (D.row_total _ _ _) (D.row_total _ _ _)

theorem row_coeff_change (A : Deck B N M l₀) (ℓ : Layout H) (s t : Site L) (ht : separation s t ≤ 1) :
    Probe.Changes (D.coeffOn A ℓ s t) (localCost ℓ) := by
  intro f U _
  refine le_trans (Cert.hits f U (D.screenOn A ℓ s) _
    (mul_nonneg zero_le_two (rowPrice_nn ℓ)) ?_ ?_) ?_
  · intro Z; exact D.row_coeff_shift A ℓ s t ht U _
  · intro Z hz
    change (∑ j, |D.coeffOn A ℓ s t U j - D.coeffOn A ℓ s t (Cert.merge U Z) j|) = 0
    rw [Cert.merge_eq,D.row_coeff_same hz U ht]
    simp
  exact (mul_le_mul_of_nonneg_right (D.row_screen_size A ℓ s) (mul_nonneg zero_le_two
    (rowPrice_nn ℓ))).trans (cost_bounds ℓ).2.2.2.2

end Mott.Wind.Signal

