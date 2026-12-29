module

public import Sweep.BaseMove
public import Sweep.CoilTotal

/-! # The active circuit charge is bounded by antisymmetric bond currents -/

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

open Spray

variable (S : Spray α)


open Sweep.Current Sweep.Bose

def atBase (s : α → Site L) (q : α → ℝ) (f : Perm α) (x : α) :=
  if q x < 0 then s (f x) else s x

omit [NeZero L] in
theorem all_modes (p : Axis → α → Site L) (q₃ : Axis → α → ℝ) :
    scan 0 (fun i k e => flow (modeR (p i) (q₃ i) k e) univ ^ 2) =
      ∑ i, normCost (p i) (q₃ i) := by
  have he : low L 0 = univ := by ext; simp [low]
  simp only [scan,modeR_sq,normCost,Sweep.Current.neg,div_eq_inv_mul,he,score_spectrum]
  have hh (i : Axis) (k : Site L) :
      (∑ x : (univ : Finset α), ((q₃ i x):ℂ) * wave (place (p i) univ x) k) =
        ∑ x, (q₃ i x:ℂ) * wave (p i x) k :=
    sum_attach univ (fun x => (q₃ i x:ℂ) * wave (p i x) k)
  simp_rw [hh]

def baseMass (s : α → Site L) (q₃ : Axis → α → ℝ) (f : Perm α) :=
  scan 0 fun i k e => flow (modeR (atBase s (q₃ i) f) (q₃ i) k e) univ ^ 2

theorem base_pos (s : α → Site L) (q₃ : Axis → α → ℝ) (f : Perm α) :
    0 ≤ baseMass s q₃ f := by
  unfold baseMass
  rw [all_modes (fun i => atBase s (q₃ i) f)]
  exact sum_nonneg fun i _ => norm_pos _ _

def baseBudget (L Q : ℕ) (X : ℝ) :=
  4 * (3 * Q * (L:ℝ)^3 + X) * (1+512000*Q)

omit [Fintype ι] in
theorem base_charge (hf : Embedded D s q₃) (hq : Crowded s Q) (c : Toss ι) :
    chargeMass s q₃ univ ≤ baseBudget L Q (baseMass s q₃ (D.run c)) := by
  have hc := crowded_card hq univ
  rw [card_univ] at hc
  rw [← full_partial,partialMass,tested,all_modes (fun _ => s),baseMass,
    all_modes (fun i => atBase s (q₃ i) (D.run c))]
  have hh (i : Axis) : normCost s (q₃ i) ≤
      4 * (Q * (L:ℝ)^3 + normCost (atBase s (q₃ i) (D.run c)) (q₃ i)) * (1+512000*Q) := by
    refine le_trans (transport_norm (t := atBase s (q₃ i) (D.run c)) hq
      (fun x => (hf.2 i c x).1) (D.run c) (hf.1 c)
      (fun x => by unfold atBase; split <;> simp)) ?_
    gcongr
  refine (sum_le_sum fun i _ => hh i).trans_eq ?_
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card Axis = 3 from Fintype.card_fin 3,Nat.cast_ofNat,baseBudget]
  ring

theorem base_estimate (hb : D.Built) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) (hg : sizing L Q J N m t R) (i : Axis) (c : Toss ι) :
    (fair ι).law.eval (fun u => self (q₃ i) (D.run u)) ≤
      (Q * (L:ℝ)^3 * r + 1) * totalBill Q J N m t L R (flow (q₃ i) univ)
        (baseBudget L Q (baseMass s q₃ (D.run c)))
        (failureLoss D (uniformPins α hp hu) r s Q m) := by
  have := base_pos s q₃ (D.run c)
  exact total_estimate D _ (covers_all D hp hu) hb (fun _ => rfl) hp hu hf hg
    (by unfold baseBudget; positivity) (fun hq => base_charge D hf hq c) i

end Mott.Wind.Resolvent
