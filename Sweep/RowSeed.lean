module

public import Sweep.RowSample

/-! # Anchor a preassigned root without choosing the coins conditionally -/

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


theorem Quota.not_both (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u Z₀ L)
    (hw : 4*m ≤ 2^(8*u)) (w : BoxDraw ℓ (212*u) (Wind.fine u)) (f : Point → Point)
    (hf : ∀ X, Deep H (36*ℓ.B) X (f X))
    (he : promised F ℓ A ε i₀ z D₀ ((1/4:ℝ)^ℓ.capacity)) :
    (fair ι).law.event (fun c => ¬D₀ c ∧ samples F ℓ A i₀ z c (212*u) (Wind.fine u) η w f) ≤
      flag (lostHalf ℓ (grid ℓ (212*u) (Wind.fine u) w) A) + 1/(Z₀:ℝ) := by
  by_cases hn : lostHalf ℓ (grid ℓ (212*u) (Wind.fine u) w) A
  · rw [flag_one hn]
    exact (((fair ι).law.event_le _).trans_eq (fair ι).total).trans
      (le_add_of_nonneg_right (by positivity))
  rw [flag_zero hn,zero_add]
  let E (c) := ¬D₀ c ∧ samples F ℓ A i₀ z c (212*u) (Wind.fine u) η w f
  obtain ⟨U,V,hu,hb⟩ := d.twice (P₀ := (fair ι).law) (Q₀ := E) h hw w hn f hf (fun _ h' => h'.2)
  refine le_of_mul_le_mul_left (hb.trans (((fair ι).law.event_mono (fun _ _ hh =>
    ⟨hh.1.1,hh.2⟩)).trans ((he U V _ hu).trans ?_))) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_cap h) (by positivity))
  rw [← mul_pow]
  norm_num

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

theorem RowChain.start (h : Climb ℓ g u Z₀ L)
    (d : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (hw : 4*m ≤ 2^(8*u)) (z : Port p N M)
    (hf : ∀ v X, Deep H (36*ℓ.B) X (centres v X))
    {stat : Toss ι → ℝ} (hs : ∀ c, stat c ≤ 1)
    (hb : ∀ c, stat c ≤ 2*(unif (BoxDraw ℓ (212*u) (Wind.fine u))).eval
      (fun w => (unif (Site t)).event
        (fun v => samples (Fs 0) ℓ (As 0) i₀ z c (212*u) (Wind.fine u) (loss 0) w (centres v)))) :
    (fair ι).law.eval stat ≤ (fair ι).law.event (covering Fs ℓ As z j) +
      2*lacks ℓ (212*u) (Wind.fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  have dq := d.quota 0 (Nat.zero_le _)
  have := dq.nonzero
  obtain ⟨D,hD,hE⟩ := d.relay h z (Nat.zero_le _)
  let W := unif (BoxDraw ℓ (212*u) (Wind.fine u))
  let T := unif (Site t)
  let P := (fair ι).law
  let R (c : Toss ι) w (v : Site t) := flag (¬D c ∧
    samples (Fs 0) ℓ (As 0) i₀ z c (212*u) (Wind.fine u) (loss 0) w (centres v))
  have hl : P.eval stat ≤ P.event D + 2*(lacks ℓ (212*u) (Wind.fine u) (As 0) + 1/(Z₀:ℝ)) := by
    have hi (c : Toss ι) (_ : c ∈ P.dom) :
        stat c ≤ flag (D c) + 2*W.eval (fun w => T.eval (R c w)) := by
      by_cases hh : D c
      · rw [flag_one hh]
        exact (hs c).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two
          (Weighted.eval_nonneg _ (fun _ _ => Weighted.eval_nonneg _ (fun _ _ => flag_nonneg _)))))
      rw [flag_zero hh,zero_add]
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
  have hh := P.event_or (covering Fs ℓ As z j)
    (fun c => D c ∧ ¬onwards Fs ℓ As z 0 j c)
  have hm : P.event D ≤ _ := le_trans (Weighted.event_mono _ (fun c _ hc => by
    by_cases he : covering Fs ℓ As z j c
    · exact Or.inl he
    exact Or.inr ⟨hc,fun h' => he (fun b hb => h' b (Nat.zero_le b) hb)⟩)) hh
  rw [Nat.sub_zero] at hE
  have ht := hE.trans (mul_le_mul_of_nonneg_left (small_cap h) (Nat.cast_nonneg _))
  rw [add_div,show 2/(Z₀:ℝ) = 2*(1/(Z₀:ℝ)) by ring,show (j:ℝ)/Z₀ = j*(1/(Z₀:ℝ)) by ring]
  unfold P at *
  linarith only [hl,hm,ht]

end Mott.Wind
