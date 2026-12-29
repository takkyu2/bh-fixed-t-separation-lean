module

public import Sweep.PinDiagonal
public import Sweep.OffDiagonal

/-! # Uniform concentration of each fixed cycle length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


open Profile
variable {A : Weighted (Site L)} {η z c : ℝ}


theorem quiet_chosen [NeZero L] (ha : A.total = 1) (hs : sparse A η) (hw : width R ≤ L)
    (hη : 0 ≤ η) (hc : 0 ≤ c) (j : ℕ)
    (hf : ∀ x y, P.law.eval (distinctAt x y j) ≤
      P.law.eval (fun q => chosen j L q x) * P.law.eval (fun q => chosen j L q y) +
        z + c * flag (separation x y ≤ R)) :
    quiet P.law A (chosen j L) (z + c * (η * (width R:ℝ)^3) + j * η) := by
  rw [quiet,mean_square,P.law.eval_swap A (chosen j L)]
  refine (A.eval_mono fun x _ => (cross_root P hs hη x j).trans
    (add_le_add (A.eval_mono fun y _ => hf x y) le_rfl)).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_right,Weighted.const_eval _ ha,sq]
  linarith only [mul_le_mul_of_nonneg_left (near_eval ha hs hw hη) hc]

theorem root_price (m j : ℕ) (r β : ℝ) (hz : 0 < z) :
    ∃ d R : ℕ, d ≤ R ∧ ∃ η : ℝ, 0 < η ∧
      rootCost j r β * tagGap m d j β (Real.exp (-(R:ℝ))) +
      rootCost j r β * compareCost m β * (η * (width (2*R+1):ℝ)^3) + j * η ≤ z := by
  let C := rootCost j r β
  let A := fun d : ℕ => 2*Real.exp (-(d:ℝ))*compareCost m β
  have h₀ : Tendsto (fun d => C * A d) atTop (𝓝 0) := by
    simpa only [A,mul_zero,zero_mul] using
      (((radius_decay.const_mul 2).mul_const (compareCost m β)).const_mul C)
  obtain ⟨d,hd⟩ := (h₀.eventually (gt_mem_nhds hz)).exists
  let B := fun ε => C * (A d + mismatch m d j β ε)
  have hc : Continuous B := by unfold B mismatch; fun_prop
  have h₁ : Tendsto (fun R : ℕ => B (Real.exp (-(R:ℝ)))) atTop (𝓝 (C * A d)) := by
    have hh : B 0 = C * A d := by simp [B,mismatch]
    rw [← hh]
    exact (hc.continuousAt.tendsto.comp radius_decay)
  obtain ⟨R,hr,hR⟩ := ((h₁.eventually (gt_mem_nhds hd)).and (eventually_ge_atTop d)).exists
  let g := fun η : ℝ => B (Real.exp (-(R:ℝ))) +
    C * compareCost m β * (η * (width (2*R+1):ℝ)^3) + j * η
  have hg : Continuous g := by unfold g; fun_prop
  have ht : g 0 < z := by simpa only [g,zero_mul,mul_zero,add_zero] using hr
  obtain ⟨η,hη,hu⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ht))).exists
  exact ⟨d,R,hR,η,hη,le_of_lt hu⟩

theorem steady_chosen (m k : ℕ) (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w) :
    steady m r w (chosen (k+1)) := by
  intro z hz
  let β := ((m+1:ℕ):ℝ)*w
  obtain ⟨d,R,hd,η,hη,hh⟩ := root_price m (k+1) r β hz
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (width (2*R+1)),eventually_ge_atTop (k+1+(k+1)),
    sized_tail m β (Real.exp_pos (-(R:ℝ)))] with L hL hk hs
  have hl : 3 ≤ L := by unfold width at hL; omega
  have hk' : k+1+(k+1) ≤ L^3 := hk.trans (Nat.le_self_pow (by decide) L)
  let : NeZero L := ⟨by omega⟩
  intro n b P A hA hη'
  have H : Dilute (cubicGraph L) (L^3) n m (cubicRates L r) (w/((n+1:ℕ):ℝ)) :=
    cubic_dilute_of_rate hl hr ha hw
  obtain ⟨h,hh',h₀⟩ := H.center (by omega)
  exact quiet.increase (quiet_chosen P hA hη' hL hη.le
    (mul_nonneg (rootCost_nn _ _ _) (compareCost_pos m β).le) (k+1)
    (distinct_bound P H hh' h₀ le_rfl le_rfl hs hr (by unfold width at *; omega) hd hk')) hh

end Mott.Tags
