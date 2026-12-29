module

public import Sweep.Timing
public import Sweep.Area
public import Winding.Uniform

/-! # Uniform pair and individual winding bounds on compact exchange intervals -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}


def Segment (s t : ℝ) :=
  ∃ R a p : ℝ, 0 < R ∧ 0 < a ∧ 0 < p ∧ ∀ᶠ L : ℕ in atTop,
    ∀ u ∈ Set.Icc s t, ∀ r, 0 < r → r ≤ R →
      p ≤ P₂ L r (beta u r) + 1 / ((L^3:ℕ):ℝ) ∧
      31/32 ≤ Marked.tail L r (beta u r) (L^2) ∧
      ∀ i, a ≤ I L r (beta u r) i / L

set_option maxHeartbeats 800000 in
theorem Fit.dyadic (h : Fit b g K t v z H R B y σ)
    (hs : 2048 ≤ s) (hl : (z:ℝ)^100000 ≤ s) (hu : s ≤ (z:ℝ)^100001) :
    Segment s (2*s) := by
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.size.dyadic_rows hl hu
  obtain ⟨F⟩ := markers h.size.height_pos M (coverCost_pos h.size.layout.base_pos) h.target_pos
  let γ := F.b/F.K
  have hγ : 0 < γ := div_pos F.amount (Nat.cast_pos.mpr F.count)
  obtain ⟨m₀,hm⟩ := (h.all_enough M (chartCount b)).exists
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨δ,gain h.size.layout (γ/2),(densityGain h.size.layout γ (target z))^2,
    hδ,gain_pos (half_pos hγ) _,pow_pos (densityGain_pos _ hγ h.target_lt) _,?_⟩
  let Y := max (↑(b^(4*m₀):ℕ):ℝ) (2*chartCost b/(γ/2))
  filter_upwards [uniform_volume (h.size.base hr) F le_rfl h.target_lt Y,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨inst,u,Z,d',hd,hc,hx,hy,ha⟩ := hbox
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy
  let : NeZero (3*H) := ⟨by have := h.size.height_pos; omega⟩
  have hit := h.assemble hr hd hc hx hy₁ hm
  intro time ht r hp he
  obtain ⟨w',d,m,w,hw,T⟩ := h₀ time ht r hp he
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.size.rate (show 0 < w' by omega)).ne'
  have hh : (M+1)*(N+1) = (M+1)*R*w' := by rw [Nat.mul_assoc,hn]
  have hsh := h.size.sheet hr hn.symm
  have hout := h.size.outlook hr hw
  have hbox := ha T hsh hout hh
  have hq := hc.quality (hx.resize hd)
  refine ⟨hbox.pair_bound hL (zone_of_size rfl hc.short) hq.strata.fits hc.mass T.mesh
    hγ h.target_lt,?_,?_⟩
  · exact Marked.area_lower T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short)
      (outlook_resize hout hd) hh (hsh.resize hd) ((h.size.base hr).costs hd hc hx) hc (hx.resize hd)
  have hm' := hbox.mark (zone_of_size rfl hc.short) hq.strata.fits hc.mass hγ h.target_lt
  have hξ := densityGain_pos (h.size.layout.resize hd) hγ h.target_lt
  have hs' : 0 < time := by linarith [ht.1]
  have lower := giant_from_box (ℓ := h.size.layout.resize hd) (N := N) (M := M) (u₀ := u)
    (γ := γ/2) (ζ := target z) T hL ⟨h.size.height_pos,hH⟩ (zone_of_size rfl hc.short) rfl
    (outlook_resize hout hd) hh (hsh.resize hd) hc (hx.resize hd) hit hm'
    (div_nonneg hξ.le (by norm_num)) (half_pos hγ) hy₂
  exact fun i => (lower i).trans (div_le_div_of_nonneg_right
    (giant_self_le L hp.le (beta_pos hs' hp).le i _) (Nat.cast_nonneg _))

theorem dyadic_lower : ∃ s₀ : ℝ, 2048 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → Segment s (2*s) := by
  obtain ⟨b,g,σ,h⟩ := radix_exists
  obtain ⟨s₀,hs⟩ := eventually_atTop.mp (at_all_temperatures h)
  refine ⟨max 2048 s₀,le_max_left _ _,fun s he => ?_⟩
  obtain ⟨hl,_,_,_,_,_,_,_,_,hf,h₁,h₂⟩ := hs s ((le_max_right _ _).trans he)
  exact hf.dyadic hl h₁ h₂


theorem Segment.glue {x y z : ℝ} (h : Segment x y) (k : Segment y z) : Segment x z := by
  obtain ⟨R,a,p,hR,ha,hp,h⟩ := h
  obtain ⟨S,b,q,hS,hb,hq,k⟩ := k
  refine ⟨min R S, min a b, min p q, lt_min hR hS, lt_min ha hb, lt_min hp hq, ?_⟩
  filter_upwards [h,k] with L hL kL
  intro u hu r hr he
  rcases le_total u y with h' | h'
  · obtain ⟨h₁,ht,h₂⟩ := hL u ⟨hu.1,h'⟩ r hr (le_min_iff.mp he).1
    exact ⟨(min_le_left _ _).trans h₁, ht, fun i => (min_le_left _ _).trans (h₂ i)⟩
  · obtain ⟨h₁,ht,h₂⟩ := kL u ⟨h',hu.2⟩ r hr (le_min_iff.mp he).2
    exact ⟨(min_le_right _ _).trans h₁, ht, fun i => (min_le_right _ _).trans (h₂ i)⟩

theorem compact_lower : ∃ S : ℝ, 2048 ≤ S ∧ ∀ B : ℝ, S ≤ B → Segment S B := by
  obtain ⟨S,hS,h⟩ := dyadic_lower
  have hs : 0 < S := by linarith
  have aux : ∀ n : ℕ, Segment S (2^(n+1)*S) := by
    intro n
    induction n with
    | zero => simpa using h S le_rfl
    | succ n ih =>
      rw [pow_succ, mul_comm (2^(n+1):ℝ), mul_assoc]
      exact ih.glue (h _ (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))))
  refine ⟨S,hS,fun B _ => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/S) (by norm_num : (1:ℝ) < 2)
  have hB : B ≤ 2^(n+1)*S := by
    exact (div_le_iff₀ hs).mp (hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  obtain ⟨R,a,p,hR,ha,hp,he⟩ := aux n
  exact ⟨R,a,p,hR,ha,hp,he.mono fun _ hL u hu => hL u ⟨hu.1,hu.2.trans hB⟩⟩

end ScaleChoice
end Mott.Wind

