module

public import Sweep.DeckWind

/-! # A temperature-independent macroscopic length fraction carries a linear winding moment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

variable {Y Z m : ℕ}


open Marked

open Recorder

def macroLower :=
  ∃ s δ c ρ : ℝ, 2048 ≤ s ∧ 0 < δ ∧ 0 < c ∧ 0 < ρ ∧
    ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ᶠ L : ℕ in atTop, ∀ i, c*x ≤ exactMean squares (sizeCut (L^3) ρ) L r (beta x r) i / L

set_option maxHeartbeats 3200000 in
theorem Fit.macro_wedge (f : Fit b g K t v z H R B y σ)
    (hk : 2*(factor b*(100003+3*v)+32768) ≤ K) (hk' : 2*(200000+3*v) ≤ K) :
    macroLower := by
  have h := f.size
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  have hp₀ : 0 < s := by linarith only [hs]
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨F⟩ := markers h.height_pos M (mul_pos zero_lt_two (coverCost_pos h.layout.base_pos)) f.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  let η := densityGain h.layout γ (target z) / 4 * γ
  have hη : 0 < η := mul_pos (div_pos (densityGain_pos _ hγ f.target_lt) (by norm_num)) hγ
  obtain ⟨m₀,hm₀⟩ := (f.all_enough M (2*chartCount b)).exists
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  let ρ := densityGain h.layout γ (target z) / 4
  have hρ : 0 < ρ := div_pos (densityGain_pos _ hγ f.target_lt) (by norm_num)
  let a := macroGain h.layout ρ η (Plots.budget b)
  have ha : 0 < a := macroGain_pos _ hρ hη (Plots.budget_nonneg b)
  refine ⟨s,min δ 1,a/(2*s),ρ/3,hs,lt_min hδ one_pos,by positivity,by positivity,?_⟩
  let Y₀ := max (↑(b^(4*m₀):ℕ):ℝ) (2*Plots.surveyCost b/η)
  let Y₁ := max Y₀ (max (F.K:ℝ) (max (2/F.b) (2/F.x)))
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hf := h.base hr
  intro x ht r hp he
  obtain ⟨k,hi,x',hy,rfl⟩ := split_period hp₀ ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ x' hy r hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  filter_upwards [extended hf κ hd hp (le_min_iff.mp he).2 Y₁,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨u,Z,d',hh,hc,hx,hY⟩ := hbox
  obtain ⟨hy',hY⟩ := max_le_iff.mp hY
  obtain ⟨hv,hfee⟩ := max_le_iff.mp hy'
  obtain ⟨hk₁,hY⟩ := max_le_iff.mp hY
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hY
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) h.height_pos).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hz := zone_of_size (ℓ := h.layout.resize hh) rfl hc.short
  have hh' := f.circuit hk hr hh hc hx hv hm₀
  have he' := (weaken_extra hx).resize hh
  have hs' := (h.sheet hr hn.symm).resize hh
  have ho := outlook_resize (h.outlook hr hw) hh
  have hl := stack_box (ℓ := h.layout.resize hh) (z := Z) F (Nat.cast_le.mp hk₁)
    le_rfl f.target_lt hb₁ hb₂ (f.thin hh) T E hL ⟨h.height_pos,hH⟩ hz ho
    (h.both_cost hr) (h.double_rows hr) h.wide_tile (h.doubled hr hk') hj hs'
    hh'.start hx.rows hc he'
  intro i
  have hl' : ↑(κ+1:ℕ)*a ≤ exactMean squares (sizeCut (L^3) (ρ/3)) L r (beta (↑(κ+1:ℕ)*x') r) i / L :=
    macro_winding T E hm hL ⟨h.height_pos,hH⟩ hz rfl ho (h.both_cost hr)
      hj hs' hc he' hh' hl hγ f.target_lt hfee i
  rw [mul_left_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hy.2 ha.le) (Nat.cast_nonneg _)) hl'

theorem macro_lower : macroLower := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨_,_,_,_,_,_,_,h,hk,hk'⟩ := (twin_fit hb).exists
  exact h.macro_wedge hk hk'

end ScaleChoice
end Mott.Wind

