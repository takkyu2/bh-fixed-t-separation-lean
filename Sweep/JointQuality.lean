module

public import Sweep.StackPanel
public import Sweep.StripGather
public import Sweep.StripScarce
public import Mott.PanelGain

/-! # Combining the one-strip occupation estimates with full-period short arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}


variable {τ : Type} {p d K : ℕ}

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero p]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
namespace Atlas
variable {Y : Weighted (Tip (Site L) p)} {D : ℝ}
variable {t i l J t₁ t₂ : ℕ} {c Z ξ δ η α ρ : ℝ}


variable {κ A : ℕ}


structure JoinedQuality (ℓ : Layout H) (κ l j k i m A : ℕ) (ε D Z ξ δ ρ : ℝ) : Prop where
  strata : ℓ.Density l j
  width : 2048*ℓ.B ≤ H
  small : k ≤ l
  level : k ≤ ℓ.n
  adjacent : 3 ≤ ℓ.b^(l-k)
  scale : 2*((H:ℝ)^3*2^k) ≤ Z
  rings : Bands ℓ i A
  time : κ+1 ≤ ℓ.b^i
  shells : 8*(A+1) ≤ m
  many : 0 < A
  sign : 0 ≤ δ
  pay : ℓ.cost*2 ≤ A*δ^2
  discard : ε^4 + 2*(ℓ.risk 0 D (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + 1/128) ≤ 1/8
  scarce : ℓ.risk 0 D (ε^15) + ε + 1/128 + ρ ≤ 1/32
  poor : ℓ.factor l k * ℓ.risk k D (ε^15) + (ε^15)^(2^k) +
    Z * (ℓ.factor l k * ρ) ≤ ξ
  early : δ + ℓ.noise i m (ε^3) + ℓ.bulk i m / (ℓ.sideAt k:ℝ)^3 +
    ℓ.factor l k * (ℓ.fringe i m + ℓ.bulk i m * ℓ.risk i D (ε^3)) +
    ℓ.factor l k * ρ ≤ ξ

theorem StripPanel.joint_checks (P : StripPanel ℓ N M C S ε D Y)
    (B : StackPanel ℓ κ N M C S ε D Y)
    (hq : JoinedQuality ℓ κ l j k i m A ε D Z ξ δ ρ) (hz : 0 < Z)
    (ht : Tight ℓ Y l k t₁ ξ) (ht' : Tight ℓ Y l k t₂ ξ)
    (hr : 2*(rush ℓ N M t₁ / ℓ.space) ≤ ρ)
    (hr' : (↑(2*(κ+1)^2*rush ℓ N M t₁:ℕ):ℝ) / ℓ.space ≤ ρ) :
    Checks (Y.paired (unif (ℓ.Index l))) t₁ t₂ Z ξ (ℓ.small L l k) := by
  have hh := mul_le_mul_of_nonneg_left hr (ℓ.factor_nonneg l k)
  have hh' := mul_le_mul_of_nonneg_left hr' (ℓ.factor_nonneg l k)
  have hl := hq.strata.fits
  refine ⟨fun v => ?_,fun v => (P.margin hl hq.small v t₁).trans ht,
    fun v => (P.margin hl hq.small v t₂).trans ht',fun v w _ => ?_⟩
  · exact (P.poor hl hq.small hq.level hz hq.scale v t₁).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hh hz.le) _).trans hq.poor)
  exact (B.early hl hq.small hq.rings hq.time hq.shells hq.many hq.sign hq.pay v w t₁).trans
    ((add_le_add_right hh' _).trans hq.early)

def share (H M : ℕ) (c : ℝ) := 1/(8*c*(2*absorberFactor H M))

theorem share_pos (hH : 0 < H) (M : ℕ) (hc : 0 < c) : 0 < share H M c := by
  have := absorberFactor_pos hH M
  unfold share; positivity

variable {dt dx : ℝ}
theorem StripPanel.joint_gain (P : MeshLaw p J (cubicRates L r) h dt)
    (B : StripPanel ℓ N M C S ε D P.law) (B' : StackPanel ℓ κ N M C S ε D P.law) (hL : 3 ≤ L)
    (hc : 0 < c) (hp : (p:ℝ) ≤ c*ℓ.space)
    (hq : JoinedQuality ℓ κ l j k i m A ε D Z ξ δ ρ)
    (he : Comparison (Fintype.card (ℓ.Index l)) p J (6*ℓ.sideAt k) (ℓ.sideAt l ^ 3)
      t₁ t₂ dt r Z ξ dx η)
    (ha : 0 ≤ α) (hη : 12*Z^2*η ≤ α^2) (hα : η/2 + 16*(ℓ.b^(l-k):ℕ)*α ≤ 1/16)
    (ht : Tight ℓ P.law l k t₁ ξ) (ht' : Tight ℓ P.law l k t₂ ξ)
    (hr : 2*(rush ℓ N M t₁ / ℓ.space) ≤ ρ)
    (hr' : (↑(2*(κ+1)^2*rush ℓ N M t₁:ℕ):ℝ) / ℓ.space ≤ ρ) :
    (share H M c)^2 ≤ P.law.eval (fun q => pair q.2) + 1 / (p:ℝ) := by
  have hn : 2 ≤ p := by rw [P.filling,site_card]; have := Nat.pow_le_pow_left hL 3; omega
  refine pair_from_meetings P.law P.total hn hc (mul_pos zero_lt_two (absorberFactor_pos ℓ.width M))
    t₁ (ℓ.area L l) ?_ ((B.meetings_le hq.width hq.strata t₁ hc.le hp).trans
      (add_le_add_left hq.discard _))
  have hl := hq.strata.fits
  exact large_mass P (B.zone.linked hL hl hq.small r)
    (B.joint_checks B' hq (zero_lt_one.trans_le he.scale) ht ht' hr hr') he hq.adjacent ha hη
    (Layout.area_mosaic L hq.small ℓ) hα
    ((B.scarce hq.width hl t₁).trans ((add_le_add_right hr _).trans hq.scarce))


end Atlas
end Mott
