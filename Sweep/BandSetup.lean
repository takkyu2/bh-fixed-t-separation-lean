module

public import Sweep.BandBranch
public import Sweep.FoldResult

/-! # A single volume-independent calendar and layout shared by the energy and band estimates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule Marked

set_option exponentiation.threshold 200000

open Wind
variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}


open Wind.Scale


open Spatial


structure Setup (v G : ℝ) where
  s : ℝ
  q : ℝ
  w : ℝ
  θ : ℝ
  ε : ℝ
  V : ℕ
  Q : ℕ
  b : ℕ
  d : ℕ
  l₀ : ℕ
  κ : ℕ
  m : ℕ
  H : ℕ
  M : ℕ
  N : ℕ
  C : ℕ
  S : ℕ
  g : ℕ
  R : ℕ
  k₀ : ℕ
  j : ℕ
  ℓ : Layout H
  T : Timing s G⁻¹ q V Q b d l₀ w
  E : Weeks κ l₀ m
  mesh : MeshSize (2*v/G) G⁻¹ w m
  look : Outlook ℓ M R b k₀ j V θ q ε
  extra : extraTest ℓ M R b k₀ j θ q
  rows : 2*(C+S) ≤ M
  options_le : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768
  size : (M+1)*(N+1) = Q*b
  sheet : Sheet ℓ N M R b k₀ j C S θ ε
  base : Base ℓ g M C S ε
  unit : G⁻¹ ≤ 1
  strong : Short.boosted G⁻¹ ≤ Mott.strength
  cold : 1 ≤ v
  repulsion : 10^19 ≤ G
  tail : Sweep.G ≤ G

variable {v G : ℝ}
namespace Setup
variable (B : Setup v G)
include B

theorem positive : 0 < G := by linarith only [B.repulsion]
theorem length : ((B.m+1:ℕ):ℝ) * B.w = v*G :=
  B.mesh.length.symm.trans (Sweep.exchange_time v B.positive)

omit B in
theorem build :
    ∃ σ g₀ : ℝ, 2048 ≤ σ ∧ 10^19 ≤ g₀ ∧
      ∀ v > (0:ℝ), ∀ G ≥ g₀, σ ≤ 2*v/G → Nonempty (Setup v G) := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,K,v,z,H,R,B,h,hk⟩ := (open_sizing hb).exists
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂

  let δ₀ := min δ (min 1 (Mott.strength/Real.exp (1/10)))
  have hd₀ : 0 < δ₀ := lt_min hδ (lt_min one_pos (div_pos Mott.strength_pos (Real.exp_pos _)))
  refine ⟨s,max (10^19) (max Sweep.G δ₀⁻¹),hs,le_max_left _ _,?_⟩
  intro v₀ _ G hg ht
  obtain ⟨hG,hG₀,hδ₀⟩ :=
    (show 10^19 ≤ G ∧ Sweep.G ≤ G ∧ δ₀⁻¹ ≤ G from
      ⟨(le_max_left _ _).trans hg,max_le_iff.mp ((le_max_right _ _).trans hg)⟩)
  have hG' : 0 < G := by linarith
  have hv : 1 ≤ v₀ := by
    have h₁ := (le_div_iff₀ hG').mp (hs.trans ht)
    linarith
  have hp := inv_pos.mpr hG'
  have he := (inv_le_comm₀ hG' hd₀).mpr hδ₀
  have hf := h.base hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp (le_min_iff.mp he).2
  have hb₀ : Short.boosted G⁻¹ ≤ Mott.strength := by
    rw [Short.boosted,mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).mp hr₂
  generalize hx : 2*v₀/G = x at ht
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith only [hs] : 0 < s) ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy G⁻¹ hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  exact ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,T,E,hx.symm ▸ hm,h.outlook hr hw,h.both_cost hr,h.double_rows hr,
    h.doubled hr hk,hj,h.sheet hr hn.symm,hf,hr₁,hb₀,hv,hG,hG₀⟩⟩

end Setup

end Mott.Profile
