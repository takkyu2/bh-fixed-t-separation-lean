module

public import Sweep.PacketVector
public import Sweep.PacketAccount

/-! # The local return packet on retained switches and its error in every frequency window -/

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

open Sweep.Current Sweep.Bose

variable [NeZero L] {R : ℝ} {m : ℕ}

open Spray

variable (S : Spray α)


omit [Fintype α] in
theorem partial_nonnegative (R : ℝ) (s : α → Site L) (q₃ : Axis → α → ℝ) (B : Finset α) :
    0 ≤ partialMass R s q₃ B := by
  unfold partialMass tested scan
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (green_pos _).le (sum_nonneg fun _ _ => sq_nonneg _))

omit [Fintype α] in
theorem partial_change (R : ℝ) (s : α → Site L) (u v : Axis → α → ℝ) (B : Finset α) :
    partialMass R s u B ≤ 2 * partialMass R s v B + 2 * chargeMass s (u-v) B := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (partial_le R _ _ _) zero_le_two))
  simp only [partialMass,tested,← scan_mul,← scan_add]
  refine scan_mono fun i k e => ?_
  have hx : flow (modeR s ((u-v) i) k e) B =
      flow (modeR s (u i) k e) B - flow (modeR s (v i) k e) B := by
    simp only [flow,modeR_mul,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hx]
  linarith only [sq_nonneg (flow (modeR s (u i) k e) B - 2*flow (modeR s (v i) k e) B)]

def localPacket (r : ℝ) (B : Finset α) (c : Toss ι) (n : ℕ) (q₃ : Axis → α → ℝ)
    (i : Axis) (x : α) :=
  if hx : x ∈ B then cutPacket (live D B c) (1-r) n (currents q₃ B i) ⟨x,hx⟩ else 0

omit [NeZero L] in
theorem packet_identity (hs : Covers D S) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (q₃ : Axis → α → ℝ) (n : ℕ) :
    currents (tiltVector D S r B q₃ - localPacket D r B c n q₃) B =
      fun i => cutError (live D B c) (renewalMatrix D S B) (1-r) n (currents q₃ B i) := by
  rw [show currents (tiltVector D S r B q₃ - localPacket D r B c n q₃) B =
      currents (tiltVector D S r B q₃) B - currents (localPacket D r B c n q₃) B by rfl,
    tilt_eq D S hs hc hr]
  funext i z
  simp only [Pi.sub_apply,cutError,currents,datum,localPacket,dite_eq_left z.property]

theorem packet_live (hs : Covers D S) (hb : D.Built)
    (hc : mesh (D.run c) P = B) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hf : Embedded D s q₃) {b : Site L → B} (hg : Compare (live D B c) (place s B) b Q)
    (hJ : L ≤ 2^J) (ht : 1 ≤ t) (hl : t^32 ≤ L) (R : ℝ) :
    partialMass R s (tiltVector D S r B q₃) B ≤
      2 * partialMass R s (localPacket D r B c (t^32-1) q₃) B +
      2 * (cutFactor Q J / t * (#B + chargeMass s q₃ B)) := by
  refine (partial_change R s _ _ B).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two))
  rw [chargeMass,packet_identity D S hs hc hr,← Fintype.card_coe]
  exact hg.cut_vector (live_markov D hb hc) (live_cubic D hf B c) hJ ht hl
    (renewal_matrix D S hs hb hc hr) (by linarith) (by linarith)

end Mott.Wind.Resolvent
