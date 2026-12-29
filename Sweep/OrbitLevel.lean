module

public import Mott.SpatialFlow

/-! # Centred spatial trace without grounding the field -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {r : Point → Prop} {w e : Point → ℝ} {C : ℝ}

variable {G : ℕ → Point → Prop} {s K : ℝ} {h : ℕ}
  {U : Finset E} {f : E → Point}


def meanLevel (H B b d h : ℕ) (G : ℕ → Point → Prop) (r : Point → Prop)
    (w : Point → ℝ) (o : Point) :=
  levels b (refined b h G) (patched H B r w) (h+d) o

namespace Terrain
variable (D : Terrain H B (G 0) r w e C)
include D

theorem centered (hh : H = b^h) (hr : Regime b s) (hs : 2 ≤ s) (hl : Layered b d G)
    (hK : 0 ≤ K) (ha : Sparse b d s K U (parent H ∘ f))
    (hf : ∀ i ∈ U, Inside b d o G (parent H (f i)) ∧ Safe H (32*B) (G 0) (f i) ∧ r (f i))
    {D₀ : ℝ} (he : ∀ V : Finset Point, ∑ z ∈ V, e z ≤ D₀) :
    ∑ i ∈ U, (w (f i) - meanLevel H B b d h G r w o)^2 ≤
      spatialCost b s B C * K * D₀ := by
  subst H
  have H' := D.land rfl hr hl (h := h)
  have ht := H'.trace (ha.refine hs) hK (fun i h' => Inside.refine H'.pos (hf i h').1)
  have hu := (ha.refine hs).energy H'.pos
    (fun i h' => (Inside.refine H'.pos (hf i h').1).1) H'.positive (Nat.zero_le _)
  simp only [pow_zero,one_pow,mul_one,one_mul,parent_one,expense_zero] at hu
  let v := meanLevel (b^h) B b d h G r w o
  let z := patched (b^h) B r w
  let t := paid B C e
  have hi (i) (h' : i ∈ U) :
      (w (f i) - v)^2 ≤ 2*t (f i) + 2*(z (f i) - v)^2 := by
    have hz : (w (f i) - z (f i))^2 ≤ t (f i) := D.point (hf i h').2.1 (hf i h').2.2
    linarith only [hz,sq_nonneg (w (f i) + v - 2*z (f i))]
  have hn := sum_le_sum hi
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hn
  let E := expense b t (h+d) o
  have hd : ∑ i ∈ U, t (f i) ≤ K * E := hu
  have hz : ∑ i ∈ U, (z (f i) - v)^2 ≤ price b s * K * E := ht
  have hp := price_nonneg b s
  have hb : E ≤ expenseFactor B C * D₀ := D.budget _ he
  have hE : 0 ≤ K * E := (sum_nonneg fun i _ => D.nonneg (f i)).trans hd
  refine hn.trans (le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (2+12*price b s)*K)) ?_))
  · linarith only [hd,hz,mul_nonneg hp hE]
  unfold spatialCost; exact le_of_eq (by ring)

end Terrain
end BoxGrid
end Mott
