module

public import Sweep.LaceLength
public import Sweep.LaceSwap

/-! # Total cost of the simultaneous weighted common-cycle comparison -/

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


def bill (α : Type) [Fintype α] (p : PairSettings) (b r Z A B : ℝ) :=
  6*b*(r+p.e)*Z + 4*b*p.e⁻¹*A + 6*b^2*p.e⁻¹*strengthCap α p.n p.Λ*B

omit [Fintype α] in
theorem ordered (P : Finset α) (a : α → ℝ) :
    ∑ x ∈ P, ∑ y ∈ P, (a x + a y) = 2 * (P.card:ℝ) * ∑ z ∈ P, a z := by
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring

omit [Fintype ι] in
theorem total_fee (p : PairSettings) (P : Finset α) (q : α → ℝ) (r : ℝ) (c : Toss ι) :
    ∑ a ∈ P, ∑ b ∈ P, fee D p P q r a b c =
      bill α p P.card r (arcPower (D.run c) P q) (earlyTotal (D.run c) P p.n q)
        (signalTotal D P q p.n c) := by
  simp only [fee,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold shortPair arcCost
  rw [ordered P (fun z => arc (D.run c) P q z ^ 2),ordered P (earlyPower (D.run c) P p.n q)]
  unfold bill arcPower earlyTotal
  ring

omit [Fintype ι] in
theorem total_due (p : PairSettings) (P : Finset α) (l q : α → ℝ) (r δ : ℝ) (d : ℕ) (c : Toss ι) :
    (∑ u : Fin d → P, ∑ a ∈ P, ∑ b ∈ P, due D p δ l q r u a b c) =
      (∑ u : Fin d → P, upper (D.run c) u l p.n δ) * (∑ a ∈ P, ∑ b ∈ P, fee D p P q r a b c) +
      (∑ u : Fin d → P, (upper (D.run c) u l p.n δ - lower (D.run c) u l p.n δ)) *
        (6*P.card*arcPower (D.run c) P q) := by
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  simp only [due,sum_add_distrib,← mul_sum]
  unfold arcCost
  rw [ordered P (fun z => arc (D.run c) P q z ^ 2)]
  unfold arcPower
  ring

theorem bill_mono (hp : p.Fits L Q) {i j r Z A B : ℝ} (hi : 0 ≤ i) (hj : i ≤ j)
    (hr : 0 ≤ r) (hz : 0 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    bill α p i r Z A B ≤ bill α p j r Z A B := by
  have := hp.ratio
  have := hp.floor
  unfold bill strengthCap
  gcongr

omit [Fintype ι] in
theorem due_bound (hp : p.Fits L Q) (hP : (P.card:ℝ) ≤ p.b) (hc : p.b*(2*p.n*δ) ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ) (hd : 0 ≤ δ) (hm : flow l univ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (q : α → ℝ) (d : ℕ) (c : Toss ι) :
    let f := D.run c
    (∑ u : Fin d → P, ∑ a ∈ P, ∑ b ∈ P, due D p δ l q r u a b c) ≤
      scale d * bill α p p.b (r + (4*p.b*p.n*δ+flag (collision f P p.n)))
       (arcPower f P q) (earlyTotal f P p.n q) (signalTotal D P q p.n c) := by
  intro f
  let Z := arcPower f P q
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  have ht := hp.coarse
  have hw : 0 ≤ r + (4*p.b*p.n*δ + flag (collision f P p.n)) :=
    add_nonneg hr (add_nonneg (by positivity) (flag_nonneg _))
  rw [total_due]
  obtain ⟨h₁,h₂⟩ := sample_mass hl hl' hd hm hP hc f d
  have ha := sum_nonneg (s := P) (fun a _ => sum_nonneg (s := P)
    fun b _ => fee_nn D hp hr P q a b c)
  have hh : 0 ≤ scale d := zero_le_one.trans (scale_ge d)
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ ha)
    (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 6*P.card*Z by positivity))).trans ?_
  rw [total_fee]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill_mono (α := α) hp
    (Nat.cast_nonneg _) hP hw hz (earlyTotal_pos ..) (signalTotal_pos ..)) hh)
  unfold bill Z f
  exact le_of_eq (by ring)

end Mott.Wind.Resolvent.Lace
