module

public import Sweep.DenseRelay

/-! # Test the full-period orbit length at the same root -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

theorem RowChain.dense_seed (h : Climb ℓ g u Z₀ L)
    (d : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (hw : 4*m ≤ 2^(8*u)) (z : Port p N M)
    (hf : ∀ v X, Deep H (36*ℓ.B) X (centres v X))
    {stat : Toss ι → ℝ} (keep : Toss ι → Prop) (hs : ∀ c, stat c ≤ flag (keep c))
    (hb : ∀ c, stat c ≤ 2*(unif (BoxDraw ℓ (212*u) (Wind.fine u))).eval
      (fun w => (unif (Site t)).event
        (fun v => samples (Fs 0) ℓ (As 0) i₀ z c (212*u) (Wind.fine u) (loss 0) w (centres v)))) :
    (fair ι).law.eval stat ≤ (fair ι).law.event (fun c => allDense Fs ℓ As z j c ∧ keep c) +
      2*lacks ℓ (212*u) (Wind.fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  have dq := d.quota 0 (Nat.zero_le _)
  have := dq.nonzero
  obtain ⟨D,hD,hE⟩ := d.sendDense h z (Nat.zero_le _)
  let W := unif (BoxDraw ℓ (212*u) (Wind.fine u))
  let T := unif (Site t)
  let P := (fair ι).law
  let R (c : Toss ι) w (v : Site t) := flag (¬D c ∧
    samples (Fs 0) ℓ (As 0) i₀ z c (212*u) (Wind.fine u) (loss 0) w (centres v))
  have hl : P.eval stat ≤ P.event (fun c => D c ∧ keep c) + 2*(lacks ℓ (212*u) (Wind.fine u) (As 0) + 1/(Z₀:ℝ)) := by
    have hi (c : Toss ι) (_ : c ∈ P.dom) :
        stat c ≤ flag (D c ∧ keep c) + 2*W.eval (fun w => T.eval (R c w)) := by
      by_cases hh : D c
      · rw [show (D c ∧ keep c) = keep c by simp [hh]]
        exact (hs c).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
          (Weighted.eval_nonneg _ (fun _ _ => Weighted.eval_nonneg _ (fun _ _ => flag_nonneg _)))))
      rw [flag_zero (fun he => hh he.1 : ¬(D c ∧ keep c)),zero_add]
      refine (hb c).trans ?_
      exact mul_le_mul_of_nonneg_left (Weighted.eval_mono _ fun _ _ =>
        Weighted.event_mono _ (fun _ _ h' => ⟨hh,h'⟩)) zero_le_two
    refine (P.eval_mono hi).trans ?_
    rw [Weighted.eval_add,Weighted.eval_mul,Weighted.event_flag,P.eval_swap]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    rw [lacks,Weighted.event_flag]
    have hu : W.total = 1 := unif_total _
    rw [← Weighted.const_eval _ hu (1/(Z₀:ℝ)),← Weighted.eval_add]
    apply Weighted.eval_mono
    intro w _
    rw [P.eval_swap]
    exact T.eval_upper (unif_total _) (fun v _ => dq.not_both h hw w _ (hf v) hD)
  have hh := P.event_or (fun c => allDense Fs ℓ As z j c ∧ keep c)
    (fun c => D c ∧ ¬nextDense Fs ℓ As z 0 j c)
  have hm : P.event (fun c => D c ∧ keep c) ≤ _ := le_trans (Weighted.event_mono _ (fun c _ hc => by
    by_cases he : allDense Fs ℓ As z j c
    · exact Or.inl ⟨he,hc.2⟩
    exact Or.inr ⟨hc.1,fun h' => he (fun b hb => h' b (Nat.zero_le b) hb)⟩)) hh
  rw [Nat.sub_zero] at hE
  have ht := hE.trans (mul_le_mul_of_nonneg_left (small_cap h) (Nat.cast_nonneg _))
  rw [add_div,show 2/(Z₀:ℝ) = 2*(1/(Z₀:ℝ)) by ring,show (j:ℝ)/Z₀ = j*(1/(Z₀:ℝ)) by ring]
  unfold P at *
  linarith only [hl,hm,ht]

end Mott.Wind
