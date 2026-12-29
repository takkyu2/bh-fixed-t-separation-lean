module

public import Sweep.QuartFall

/-! # A comparison hypothesis with a larger required expected number of pins -/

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


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

variable [NeZero L] {N m : ℕ} {R : ℝ}

open Sweep.Current
variable {δ : ℝ} {i : Axis}

open Spray

variable (S : Spray α)


structure QuartSize (L Q J N m t : ℕ) (R δ : ℝ) : Prop where
  size : sizing L Q J N m t R
  nonneg : 0 ≤ δ
  cap : δ ≤ 1
  rate : δ * quartPrice Q J N ≤ 1/4096
  low : bulkRate Q R ≤ 1/4096

theorem quart_extra (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (he : corePart D m B = C)
    (ha : QuartSize L Q J N m t R δ) (i : Axis) :
    quartExtra D S m s q₃ R δ i c P ≤
      4 * δ * flow (q₃ i) univ ^ 2 + (1/64)*(#C + chargeMass s q₃ C) +
        (1/256)*δ*flow (q₃ i) B ^ 2 +
        300000 * worst r (univ : Finset α) * flag (outlier D (r/4096) s Q m c B) := by
  obtain ⟨hJ,hn,hl,hm,_,_,_,hR,hL,_⟩ := ha.size
  have h₁ := ha.nonneg
  have h₂ := charge_pos s q₃ C
  have h₃ : 0 ≤ (1/64:ℝ)*(#C + chargeMass s q₃ C) := by positivity
  have h₄ : 0 ≤ (1/256:ℝ)*δ*flow (q₃ i) B ^ 2 := by positivity
  by_cases ho : outlier D (r/4096) s Q m c B
  · rw [flag_one ho,mul_one]
    linarith only [h₃,h₄,quart_extra_exception D S hs hb hc hr hp hu hf hm R h₁ ha.cap i]
  rw [flag_zero ho,mul_zero,add_zero]
  subst C
  by_cases hv : corePart D m B = ∅
  · rw [quart_extra_empty D S hc hb hf hm hv]
    positivity
  obtain ⟨hd,b,hg⟩ := of_not_not fun h => ho ⟨hv,h⟩
  have hx := primitive_zero (isolated_rest D hc (core_isolated D hc m)).2.1
    (primitive_outside D hb hc hf hm i)
  have hh : flow (q₃ i) B = flow (q₃ i) (corePart D m B) := by
    unfold flow at hx ⊢
    rw [sum_sdiff_eq_sub (core_subset D m B)] at hx
    exact sub_eq_zero.mp hx
  rw [hh]
  exact quart_extra_regular D S hs hb hc hr hp hu hf rfl hg hJ hn hl hm hd hR hL
    h₁ ha.rate ha.low i

omit [NeZero L] [Fintype ι] in
theorem large_outlier (hp : 0 < r) (s : α → Site L) (Q m : ℕ) (c : Toss ι) (B : Finset α) :
    flag (outlier D r s Q m c B) ≤ flag (outlier D (r/4096) s Q m c B) := by
  apply flag_mono
  exact fun h => ⟨h.1,fun he => h.2 ⟨he.1.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)),he.2⟩⟩

end Mott.Wind.Resolvent
