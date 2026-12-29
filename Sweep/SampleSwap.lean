module

public import Sweep.SampleControl
public import Sweep.Reindex
public import Sweep.TailBound

/-! # Finite interchange bound and invariance of the entire sampled event -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {Ω : Type} {u : Ω → Wiring p} {Y : Weighted Ω} {B : ℝ}
open Profile Tip


theorem Controlled.interchange [NeZero p] (hc : Controlled Y u n B) (hb : 0 ≤ B)
    (hy : Y.total = 1) (hn : 0 < n) (hk : k ≤ n) (hij : i ≠ j) (τ : Wiring r) :
    |Y.eval (fun z => score k (τ * swap i j) (u z)) -
      Y.eval (fun z => score k τ (u z))| ≤
    Y.eval (fun z => second k (u z)) - 2*Y.eval (fun z => gramMass (u z)) +
      moveError r k n p B := by
  have he := hc.mixed (i := i) (j := j) hb (fun X => exchangeScore X i j k τ)
    (fun X => observe X i j k τ) (fun X hx => order_test hx hij k τ)
  have hs := hc.mixed (i := i) (j := j) hb (fun X => splitScore (X i) (X j))
    (fun X f => flag (f.SameCycle (X i) (X j)))
    (fun X hx => split_test (root_mem X i) (root_mem X j) (hx.ne hij))
  have hh := Y.eval_close le_rfl (fun z _ => compare_mean hn hk hij τ (u z))
  rw [Y.eval_sub,Y.eval_add,Y.eval_add,Y.const_eval hy,Y.const_eval hy,
    Y.eval_sub,Y.eval_sub,Y.eval_mul] at hh
  unfold moveError
  rw [abs_le] at he hs hh ⊢
  constructor <;> linarith only [hh.1,hh.2,he.1,he.2,hs.1]

theorem outcome_conj (e f : Wiring p) (X : Fin r → Fin p) (k : ℕ) (τ : Wiring r) :
    outcome (e ∘ X) k τ (e * f * e⁻¹) = outcome X k τ f := by
  have ho : Order (e ∘ X) τ (e * f * e⁻¹) ↔ Order X τ f := by
    unfold Order
    apply forall_congr'
    intro i
    have hh : roots (e ∘ X) = (roots X).image e := by simp only [roots,image_image,Function.comp_def]
    rw [hh,Function.comp_apply,Function.comp_apply,next_move (root_mem X i)
      (f := f) (g := e * f * e⁻¹) (a := e) (by intro z; simp),e.injective.eq_iff]
  have hi : Function.Injective (e ∘ X) ↔ Function.Injective X :=
    ⟨fun h _ _ h' => h (congrArg e h'),e.injective.comp⟩
  simp only [outcome,hi,ho,Long,Function.comp_apply,Marked.orbit_conj]

theorem score_central (k : ℕ) (τ : Wiring r) : Central (score (p := p) k τ) := by
  intro e f
  let a := Equiv.arrowCongr (Equiv.refl (Fin r)) e
  rw [score,score,← unif_equiv a]
  exact Weighted.eval_congr _ fun X _ => outcome_conj e f X k τ

theorem second_central (k : ℕ) : Central (second (p := p) k) := by
  intro e f
  rw [second,second,Short.central k p e f]

end Mott.Marks
