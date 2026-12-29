module

public import Sweep.ShardMiss

/-! # A polynomial deterministic majorant and the fully marked initial scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


namespace TestSet
variable (G : TestSet α) {J : ℝ}


def cap (G : TestSet α) := ∀ B, G.mass B ≤ 48019 * (#B:ℝ)^2

omit [Fintype α] in
theorem cap_modes {L : ℕ} [NeZero L] (s : α → Site L) {q₃ : Axis → α → ℝ}
    (hq : ∀ i z, |q₃ i z| ≤ 1) (R : ℝ) (i : Axis) {δ : ℝ} (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    (quartModes s q₃ R i hδ).cap := by
  intro B
  have hh (q : α → ℝ) (hq : ∀ z, |q z| ≤ 1) : flow q B ^ 2 ≤ (#B:ℝ)^2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) _
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s := B) fun z _ => hq z
  rw [quart_mass]
  have hv := mul_le_mul hu (hh _ (hq i)) (sq_nonneg _) zero_le_one
  have he : partialMass R s q₃ B ≤ 48018 * (#B:ℝ)^2 :=
    le_trans (scan_mono fun j k e => hh _ (modeR_size s (hq j) k e))
      (scan_const L R (sq_nonneg _))
  linarith only [hv,he]

theorem rough (hg : G.cap) (f : Perm α) (U : Finset α) :
    G.diagonal f U ≤ 2*48019^2*(Fintype.card α:ℝ)^5 := by
  let N := Fintype.card α
  have hc : #(fragments f U) ≤ 2*N :=
    (card_union_le _ _).trans (by
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans (card_le_univ _))
        ((card_filter_le _ _).trans (card_image_le.trans (card_le_univ _))))
  have hb (B : Finset α) : G.mass B ^ 2 ≤ (48019*(N:ℝ)^2)^2 :=
    pow_le_pow_left₀ (G.nonneg _) ((hg B).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ B) _) (by norm_num))) _
  refine (sum_le_sum (s := fragments f U) fun B _ => hb B).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (sq_nonneg _)).trans_eq ?_
  push_cast
  unfold N
  ring

theorem single_score (hg : G.cap) (f : Perm α) (x : α) :
    G.score f univ x ≤ 48019 := by
  have h : shard f univ x = {x} := by
    ext y
    rw [mem_singleton]
    exact ⟨fun hy => ((mem_shard.mp hy).stop (mem_univ _)).symm,fun h => h ▸ shard_self f (mem_univ _)⟩
  simpa [score,h] using hg (shard f univ x)

theorem full_arcs (hg : G.cap) (f : Perm α) :
    G.diagonal f univ + G.crossTotal f univ ≤ (Fintype.card α * (48019:ℝ))^2 := by
  have h : dark f univ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun C hc => ?_
    obtain ⟨ht,hd⟩ := mem_filter.mp hc
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mp hd (own _ _) (mem_univ _)
  have hx : ∑ x, G.score f univ x ≤ Fintype.card α * (48019:ℝ) := by
    simpa using sum_le_sum (s := univ) fun x _ => G.single_score hg f x
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun _ _ => G.score_pos _ _ _) hx _)
  simp only [diagonal_eq,darkFourth,h,sum_empty,add_zero,sq]
  rw [sum_mul]
  simp only [mul_sum]
  rw [joint_eq,sum_add_distrib]
  exact le_rfl

end TestSet

end Mott.Wind.Resolvent
