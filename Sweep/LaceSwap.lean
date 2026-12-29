module

public import Sweep.LaceTurn

/-! # Removing the common-cycle indicator in a single weighted sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}

variable {p : PairSettings} {L Q m : ℕ}
open Sweep.Chain


def stutter (p : PairSettings) (s : α → Site L) (Q m : ℕ) (U : Finset α) (c : Toss ι) :=
  p.error α m + pairLoss α p.n p.Λ * flag (¬roundSafe D s Q m p.k p.R p.δ c U)

def fee (p : PairSettings) (P : Finset α) (q : α → ℝ) (r : ℝ) (a b : α) (c : Toss ι) :=
  3*(r+p.e)*arcCost (D.run c) P q a b +
    2*p.e⁻¹*shortPair (D.run c) P p.n q a b +
    6*p.e⁻¹*strengthCap α p.n p.Λ*signalTotal D P q p.n c

def due (p : PairSettings) (δ : ℝ) (l q : α → ℝ) (r : ℝ) (u : Fin d → P)
    (a b : α) (c : Toss ι) :=
  let H := upper (D.run c) u l p.n δ
  let J := lower (D.run c) u l p.n δ
  H*fee D p P q r a b c + 3*(H-J)*arcCost (D.run c) P q a b

theorem stutter_nn (hp : p.Fits L Q) (s : α → Site L) (m : ℕ) (U : Finset α) (c : Toss ι) :
    0 ≤ stutter D p s Q m U c := by
  have h := hp.floor
  exact add_nonneg (hp.error_nn _ _) (mul_nonneg
    (by unfold pairLoss strengthCap; positivity) (flag_nonneg _))

omit [Fintype ι] in
theorem fee_nn (hp : p.Fits L Q) {r : ℝ} (hr : 0 ≤ r) (P : Finset α)
    (q : α → ℝ) (a b : α) (c : Toss ι) : 0 ≤ fee D p P q r a b c := by
  have h := hp.ratio
  have h' := hp.floor
  have hi := short_pos (D.run c) P p.n q a b
  have hs := signalTotal_pos D P q p.n c
  unfold fee arcCost strengthCap
  positivity

omit [Fintype ι] in
theorem due_nn (hp : p.Fits L Q) {r : ℝ} (hr : 0 ≤ r) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ)
    (q : α → ℝ) (u : Fin d → P) (a b : α) (c : Toss ι) :
    0 ≤ due D p δ l q r u a b c := by
  have hh := upper_nn hl hd (D.run c) p.n u
  have hi := range_self hl hd (D.run c) p.n u
  have he := sub_nonneg.mpr (hi.1.trans hi.2)
  have hx := fee_nn D hp hr P q a b c
  unfold due arcCost
  dsimp only
  positivity

theorem tilt_mean (hD : D.Built) (hp : p.Fits L Q) (h : P ⊆ U)
    (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) (ha : a ∈ P) (hb : b ∈ P)
    (hu : x ∈ witnesses u a b) (hv : y ∈ witnesses u a b) (hF : Reverses P x y F)
    (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ)
    (q : α → ℝ) (s : α → Site L) (m : ℕ) :
    |(fair ι).law.eval (tilt D l q u a b F)| ≤
    (fair ι).law.eval (fun c => due D p δ l q (stutter D p s Q m U c) u a b c) := by
  refine (reversible D hD h hx hy hne _ p.n p.Λ).trans (Weighted.eval_mono _ fun c _ => ?_)
  have hw : |intensity D P U p.n p.Λ x y c -
      reachShare (D.run c) P p.n x * reachShare (D.run c) P p.n y| ≤ stutter D p s Q m U c :=
    intensity_all D hD hp.side hp.floor hp.reach hp.noise.le hp.mean hp.cap hp.many hp.smallArc
      h hx hy hne c s m
  have h₁ := short_cost hx hy hp.reach hu hv hF hp.ratio hl hd hw q
  have h₂ := turn_all D hD hp.floor hx hy hne ha hb hF hp.ratio hp.small hl hd hl' u q p.n U c
  have hi := range_self hl hd (D.run c) p.n u
  dsimp only at h₂
  rw [mul_assoc (upper _ _ _ _ _) _ (signalTotal D P q p.n c)] at h₂
  exact (add_le_add h₁ h₂).trans (combine (C := arcCost (D.run c) P q a b) ((abs_nonneg _).trans hw)
    (share_error_le hx hy hp.reach hw).1 (by unfold arcCost; positivity)
    (lower_nn ..) (hi.1.trans hi.2) hp.ratio hp.small)

theorem score_mean (hD : D.Built) (hp : p.Fits L Q) (h : P ⊆ U)
    (ha : a ∈ P) (hb : b ∈ P) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ)
    (u : Fin d → P) (q : α → ℝ) (s : α → Site L) (m : ℕ) :
    |(fair ι).law.eval (fun c => score l q u a b (D.run c) *
       flag (linked (D.run c) (witnesses u a b))) -
      (fair ι).law.eval (fun c => score l q u a b (D.run c)) / (witnesses u a b).card| ≤
    (d+2:ℝ)*(fair ι).law.eval (fun c => due D p δ l q (stutter D p s Q m U c) u a b c) := by
  have ht : witnesses u a b ⊆ P := insert_subset ha (insert_subset hb (token_subset u))
  have hh := Weighted.eval_nonneg (fair ι).law (f := fun c =>
    due D p δ l q (stutter D p s Q m U c) u a b c) fun c _ =>
      due_nn D hp (stutter_nn D hp s m U c) hl hd q u a b c
  refine (link_decouple (fair ι).law (fun c => score l q u a b (D.run c)) D.run ht
    (insert_nonempty _ _) hh ?_).trans (mul_le_mul_of_nonneg_right ?_ hh)
  · intro x hx y hy hn F hF
    exact tilt_mean D hD hp h (ht hx) (ht hy) hn ha hb hx hy hF hl hd hl' q s m
  exact_mod_cast witness_count u a b

end Mott.Wind.Resolvent.Lace
