module

public import Sweep.LengthBill

/-! # Removing nonzero total winding and all short winding cycles -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

def kept (d : ℝ) (i : Axis) (h : History L n) :=
  if balanced d i h then energy i h else 0

def chosen (d : ℝ) (i : Axis) (h : History L n) : ℝ :=
  if balanced d i h then 1 else 0

theorem energy_nn (i : Axis) (h : History L n) : 0 ≤ energy i h :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem kept_le (hl : 0 < L) (hd : 0 ≤ d) (i : Axis) (h : History L n) :
    kept d i h ≤ cap d L * chosen d i h := by
  unfold kept chosen
  split
  · next hx =>
    rw [mul_one]
    have ht := length_bound (h := h) (i := i) hl hd (le_refl 0)
      fun A hA he => absurd he (not_lt.mpr (hx.2.1 A hA))
    simpa using ht
  rw [mul_zero]

theorem both_signs (hz : W h.2.2 i = 0) (he : energy i h ≠ 0) :
    (∃ A ∈ cycles h.1, 0 < WC h.2.2 i A) ∧ (∃ A ∈ cycles h.1, WC h.2.2 i A < 0) := by
  have ht := (turns h.1 h.2.2 i).trans hz
  have hm (h₀ : ∀ A ∈ cycles h.1, WC h.2.2 i A = 0) : False :=
    he (sum_eq_zero fun A hA => by simp [h₀ A hA])
  constructor
  · by_contra! hn
    exact hm ((sum_eq_zero_iff_of_nonpos hn).mp ht)
  by_contra! hn
  exact hm ((sum_eq_zero_iff_of_nonneg hn).mp ht)

theorem energy_split (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g)
    (hh : mass v g h ≠ 0) (i : Axis) :
    energy i h ≤ kept (price v g) i h + cap (price v g) L * (W h.2.2 i:ℝ)^2 +
      (cap (price v g) L + (L:ℝ)^3) * debt v g h := by
  have hd := debt_nn v g h
  have hc : 0 ≤ cap (price v g) L := sq_nonneg _
  have hb := energy_le hl hv hg hh i
  unfold kept
  split
  · exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  next hn =>
    by_cases he : energy i h = 0
    · rw [he]; positivity
    rw [zero_add,add_mul]
    by_cases hw : W h.2.2 i = 0
    · have hc' : ¬ ∀ A ∈ cycles h.1, (L:ℝ)*|(WC h.2.2 i A:ℝ)| ≤ price v g * A.card :=
        fun hc' => hn ⟨hw,hc',both_signs hw he⟩
      push Not at hc'
      obtain ⟨A,hA,ha⟩ := hc'
      have hp := excess_tag hl hv.le hg hh hA ha
      have : 1 ≤ debt v g h := hp.1.trans hp.2
      exact hb.trans ((add_le_add_left (le_mul_of_one_le_right hc this) _).trans
        (le_add_of_nonneg_left (by positivity)))
    have hh' : 1 ≤ (W h.2.2 i:ℝ)^2 := by rw [← sq_abs]; exact one_le_pow₀ (one_turn hw)
    exact hb.trans (add_le_add (le_mul_of_one_le_right hc hh')
      (le_add_of_nonneg_left (mul_nonneg hc hd)))

end Kernel
end Sweep
