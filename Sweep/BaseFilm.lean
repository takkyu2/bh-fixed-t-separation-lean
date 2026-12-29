module

public import Sweep.BaseField

/-! # Integrating the affine current bound over the physical switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d Q J N M t : ℕ} {r w h ε R : ℝ}

open Sweep.Current Sweep.Bose


def invoice (Q J N M t L : ℕ) (R ε X Y E : ℝ) :=
  (Q * (L:ℝ)^3 * ε + 1) * ((6 * X + basicFee Q J N M L) +
    2 * price Q J N * (4/3 * ((4*baseBudget L Q Y + spending Q J M t L R) + 48018 * E)) + 4 * E)

theorem invoice_eval {Ω : Type} (W : Weighted Ω) (hw : W.total = 1)
    (Q J N M t L : ℕ) (R ε : ℝ) (X Y E : Ω → ℝ) :
    W.eval (fun a => invoice Q J N M t L R ε (X a) (Y a) (E a)) =
      invoice Q J N M t L R ε (W.eval X) (W.eval Y) (W.eval E) := by
  simp only [invoice,baseBudget,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_right,
    W.const_eval hw]

theorem invoice_mono (Q J N M t L : ℕ) (R : ℝ) (he : 0 ≤ ε)
    {X X' Y Y' E E' : ℝ} (hx : X ≤ X') (hy : Y ≤ Y') (ha : E ≤ E') :
    invoice Q J N M t L R ε X Y E ≤ invoice Q J N M t L R ε X' Y' E' := by
  have := price_pos Q J N
  unfold invoice baseBudget
  gcongr

variable [NeZero K] (B : Book τ L K n m p d)
variable [NeZero p] [Fintype τ] [DecidableEq τ] {π : Reel p n m}

def boardLoss (he : 0 < ε) (hu : ε ≤ 1/2) (Q M : ℕ) (π : Reel p n m) :=
  failureLoss (smallCircuit B π) (uniformPins (activeFilm B) he hu) ε
    (place B.chart.site (activeFilm B)) Q M

def filmLoss (he : 0 < ε) (hu : ε ≤ 1/2) (Q M : ℕ) :=
  (spool B.slots B.z).eval fun π => boardLoss B he hu Q M (B.straight π)

variable [NeZero L]

theorem board_bill (he : 0 < ε) (hu : ε ≤ 1/2) (hg : sizing L Q J N M t R)
    (hf : B.chart.Follows π) (i : Axis) :
    (L:ℝ)^2 * (fair B.Mark).law.eval (fun c =>
      self (filmD B.slots (seam i) B.z) ((B.contacts.circuit π).run c)) ≤
      invoice Q J N M t L R ε (bondSum B.slots B.z i (fun _ => 1) ^ 2)
        (bondMass B.slots B.z) (boardLoss B he hu Q M π) := by
  have ha := base_estimate (smallCircuit B π)
    (compressed_built (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
    he hu (active_embedding B hf) hg i (fun _ => false)
  rw [bond_const,bond_mass B hf] at ha
  refine le_trans (le_of_eq ?_) ha
  rw [← Weighted.eval_mul]
  refine Weighted.eval_congr _ fun c _ => ?_
  change _ = self (datum (activeFilm B) (disp B i))
    (reduced ((B.contacts.circuit π).run c) (activeFilm B))
  rw [reduced_self _ (off_disp B i),Contacts.circuit_run,self_disp B (B.contacts.change_follows c hf)]

theorem film_bill (he : 0 < ε) (hu : ε ≤ 1/2) (hg : sizing L Q J N M t R) (i : Axis) :
    (L:ℝ)^2 * (spool B.slots B.z).eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π)) ≤
      invoice Q J N M t L R ε (bondSum B.slots B.z i (fun _ => 1) ^ 2)
        (bondMass B.slots B.z) (filmLoss B he hu Q M) := by
  have hw := spool_total B.slots B.z
  rw [← B.align_law,← Weighted.eval_mul,filmLoss,
    ← Weighted.const_eval _ hw (bondSum B.slots B.z i (fun _ => 1) ^ 2),
    ← Weighted.const_eval _ hw (bondMass B.slots B.z),← invoice_eval _ hw,
    ← Weighted.positive_eval,← Weighted.positive_eval _ (fun π => invoice _ _ _ _ _ _ _ _ _ _ _)]
  refine Weighted.eval_mono _ fun π hπ => ?_
  have hf := (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)).follows
  simpa only [Contacts.circuit_run] using board_bill B he hu hg hf i

end Mott.Wind.Resolvent
