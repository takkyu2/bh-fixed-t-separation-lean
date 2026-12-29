module

public import Sweep.ParcelStock

/-! # Price of all local errors expressed in terms of fixed-length fluctuations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {H l d : ℕ} {ℓ : Layout H} {z w : ℝ}

def regular (Y : Weighted (Tip (Site L) p)) (ℓ : Layout H) (h a : ℕ) (θ z : ℝ) :=
  ∀ l, h ≤ l → l ≤ ℓ.d → ∀ i,
    Y.eval (fun q => (q.localMass 0 (ℓ.area L l i) - 1)^2) ≤ z ∧
    Y.eval (fun q => |q.localMass a (ℓ.area L l i) - θ|) ≤ z

def leak (C : ℕ) (z : ℝ) := 4*z + 2/(C:ℝ)*33

def invoice (C : ℕ) (z w : ℝ) :=
  3*(50*(z + 2*w + leak C z + C*z) + leak C z)

theorem mean_loss (ha : A.total = 1) (C : ℕ)
    (hs : P.law.eval (fun q => (q.localMass 0 A - 1)^2) ≤ z) :
    P.law.eval (fun q => loss q.1 C A) ≤ leak C z := by
  unfold loss leak
  simp only [Weighted.eval_add,Weighted.eval_mul]
  have he : P.law.eval (fun q => (stock q.1 A - 1)^2) ≤ z := by
    simpa only [← stock_zero] using hs
  exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left (energy_mean P ha) (by positivity))

theorem fare_bound (ha : A.total = 1) (C : ℕ)
    (hr : (((2*R+1)^3:ℕ):ℝ)/k ≤ z)
    (hs : P.law.eval (fun q => (q.localMass 0 A - 1)^2) ≤ z)
    (ht : P.law.eval (fun q => |q.localMass a A - θ|) ≤ z)
    (hw : P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2) ≤ w) :
    P.law.eval (fun q => fare q C a k R θ A) ≤ invoice C z w := by
  simp only [fare,strain,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_sub,
    mass_mean P ha,invoice]
  have hm := mean_loss P ha C hs
  have hx := (exposure_mean P ha k R).trans hr
  gcongr

theorem calm {h : ℕ} (C : ℕ)
    (hr : (((2*R+1)^3:ℕ):ℝ)/k ≤ z)
    (hf : regular P.law ℓ h a θ z)
    (hw : P.law.eval (fun q => Marked.mass a q.2) - P.law.eval (fun q => Marked.mass k q.2) ≤ w) :
    tame P.law ℓ h C a k R θ (invoice C z w) := by
  intro l hh hl i
  obtain ⟨hs,ht⟩ := hf l hh hl i
  exact fare_bound P (boxLaw_total _ _ _) C hr hs ht hw

end Mott.Profile
