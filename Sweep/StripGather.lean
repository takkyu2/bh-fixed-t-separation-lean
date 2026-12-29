module

public import Sweep.StripPoor

/-! # Coverage, threshold and meeting estimates for the physical cut -/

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

namespace StripPanel
variable (P : StripPanel ℓ N M C S ε D Y)
include P

theorem poor (hl : l ≤ ℓ.d) (hk : k ≤ l) (hn : k ≤ ℓ.n)
    (hz : 0 < Z) (hu : 2*((H:ℝ)^3*2^k) ≤ Z)
    (v : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z => z.1.poor t Z (ℓ.small L l k v z.2)) ≤
      ℓ.factor l k * ℓ.risk k D (ε^15) + (ε^15)^(2^k) +
      Z * (ℓ.factor l k * (2*(rush ℓ N M t / ℓ.space))) := by
  rw [Weighted.paired_eval]
  refine (P.apply _ (fun A => ℓ.factor l k * ℓ.vacancy A k + (ε^15)^(2^k) +
    Z * (ℓ.factor l k * (2*(rush ℓ N M t / ℓ.space))))
    (fun _ {_} _ _ {_} {_} {_} h => h.poorly hl hk hn hz hu v t)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass,
    Weighted.const_eval _ P.mass]
  exact add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (P.fraction k hn) (ℓ.factor_nonneg _ _)) _) _

theorem margin (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) (t : ℕ) :
    (Y.paired (unif (ℓ.Index l))).eval (fun z => z.1.margin t (ℓ.small L l k v z.2)) ≤
      ℓ.factor l k * (Y.eval (fun q => boundaryMass t q.2) / ℓ.space) := by
  rw [Weighted.paired_eval,← Y.eval_div,← Y.eval_mul]
  exact Y.eval_mono fun q _ => P.zone.bands hl hk v t q

theorem meetings_le (hw : 2048*ℓ.B ≤ H) (hl : ℓ.Density l j) (t : ℕ)
    (hc : 0 ≤ c) (hp : (p:ℝ) ≤ c * ℓ.space) :
    Y.eval (meetings (ℓ.area L l) t) ≤
      (ε^4 + 2*(ℓ.risk 0 D (ε^15) + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + 1/128)) +
      c*(2*absorberFactor H M)*Y.eval (fun q => largest q.2) := by
  rw [← sub_le_iff_le_add,← Y.eval_mul,← Y.eval_sub]
  refine (P.apply _ (fun A => ε^4 + 2*(ℓ.vacancy A 0 +
    ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + 1/128)) ?_).trans ?_
  swap
  · simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ P.mass]
    have hh := P.fraction 0 (Nat.zero_le _)
    linarith only [hh]
  intro A ι _ _ F u σ h
  rw [Weighted.eval_sub,Weighted.eval_mul]
  have he := h.coarse hl hc hp t
  have hd := P.zone.gather_loss hw hl.fits A
  linarith only [he,hd]


end StripPanel
end Atlas
end Mott

