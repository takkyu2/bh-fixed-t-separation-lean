module

public import Sweep.PDGroup
public import Sweep.SampleControl

/-! # Summing the finite successor law with one collision estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

open PD3 PD3.Ewens
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
  {p r k : ℕ} {f : Wiring p} {e : Fin r ≃ PD3.Draw d} {Y : PD3.Draw d → Fin p}


theorem ordered_unif (e : Fin r ≃ PD3.Draw d) (F : (Fin r → Fin p) → ℝ) :
    (unif (PD3.Draw d → Fin p)).eval (fun Y => F (Y ∘ e)) =
    (unif (Fin r → Fin p)).eval F :=
  unif_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin p))) F

theorem block_score [NeZero p] (hd : ∀ i, 2 ≤ d i) (e : Fin r ≃ PD3.Draw d) (k : ℕ)
    (f : Wiring p) :
    |(∑ ρ ∈ choices (proj d) univ, score k (e.symm.permCongr ρ) f) -
    (unif (PD3.Draw d → Fin p)).eval (fun Y => flag (aligned d f Y))| ≤
      (r:ℝ)^2 * (((k:ℝ)+1)/p) := by
  let U := unif (PD3.Draw d → Fin p)
  have hn : U.eval (fun Y => flag (¬ Apart (Y ∘ e) k f)) ≤
      (r:ℝ)^2 * (((k:ℝ)+1)/p) :=
    (ordered_unif e (fun X => flag (¬ Apart X k f))).trans_le (apart_error f k r)
  have h := U.eval_close hn fun Y _ => block_error hd e k f Y
  unfold blockRead at h
  rw [U.eval_sum _ (fun ρ Y => outcome (Y ∘ e) k (e.symm.permCongr ρ) f)] at h
  have he (ρ : Equiv.Perm (PD3.Draw d)) :
      U.eval (fun Y => outcome (Y ∘ e) k (e.symm.permCongr ρ) f) =
      score k (e.symm.permCongr ρ) f :=
    ordered_unif e (fun X => outcome X k (e.symm.permCongr ρ) f)
  simpa only [he] using h

end Mott.Marks
