module

public import Sweep.Curvature
public import Sweep.Separation
public import Sweep.SharpFreeze
public import Sweep.CommonMass
public import Sweep.LogWindow
public import Sweep.OpenArcPanel
public import Sweep.Simultaneous
public import Sweep.CommonWinding
public import Sweep.LongBalance
public import Sweep.IdealEndpoint
public import Sweep.LargeBalanced
public import Sweep.WideBalance
public import Sweep.OrdinaryMass
public import Sweep.SquareMass
public import Sweep.StrongMass
public import Sweep.TicketResult
public import Sweep.ParcelResult
public import Sweep.PinMesh
public import Sweep.SoftMesh
public import Sweep.SoftCross
public import Sweep.SampleResult
public import Sweep.PDResult
public import Sweep.ExactEdges
public import Sweep.LegResult
public import Sweep.LengthResult
public import Sweep.Singular
public import Sweep.CurrentEstimate
public import Sweep.CurrentBall
public import Sweep.FlowReal
public import Sweep.ScaleResult
public import Sweep.FourthResult
public import Sweep.SlotResult
public import Sweep.PoleLinear
public import Sweep.GrainResponse

/-! # Canonical separation and individual winding at a fixed positive temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

open MeasureTheory

theorem canonical (L : ℕ) {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    Fintype.card (Site L) = L^3 ∧
    (∀ x : Config L, ∑ a, occ x a = L^3) ∧
    (∀ a : Site L, ∃ x : Config L, occ x a = L^3) ∧
    0 < Z L v g ∧ (∀ σ : Perm L, 0 ≤ law v g σ) ∧
    (∑ σ : Perm L, law v g σ) = 1 ∧
    (∀ n (h : History L n), 0 ≤ mass v g h) ∧
    HasSum (fun n => ∑ h : History L n, mass v g h) 1 ∧
    (∀ σ : Perm L, HasSum (fun n => ∑ x : Config L, ∑ w : Word L n, mass v g (σ,x,w))
      (law v g σ)) ∧ Summable (fun n => ∑ h : History L n, mass v g h * 4^n) := by
  refine ⟨Mott.site_card _,fun x => Mott.number_sum (Mott.occupation x),?_,
    Z_pos _ hv.le hg,law_nonneg hv.le hg,law_total _ hv.le hg,
    fun _ => mass_nonneg hv.le hg,mass_sum hv.le hg _,marginal hv.le hg,
    majorant_summable _ hv.le hg⟩
  intro a
  exact ⟨fun _ => a,by simp [occ,Label]⟩

theorem response {L : ℕ} (hL : 3 ≤ L) {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) (i : Axis) :
    (∀ n (h : History L n), mass v g h ≠ 0 →
      (∀ A ∈ cycles h.1, displacement h.2.2 i A = L * WC h.2.2 i A) ∧
      (∑ A ∈ cycles h.1, WC h.2.2 i A) = W h.2.2 i) ∧
    (∀ φ : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h * Real.cos (φ * W h.2.2 i))
      ((twistZ L v g i φ).re / Z L v g)) ∧
    I v g i L + J v g i L = total v g i L ∧
    HasDerivAt (free L v g i) 0 0 ∧
    HasDerivAt (deriv (free L v g i)) (total v g i L / v) 0 ∧
    Y v g i L = (L:ℝ)^2 * deriv (deriv (free L v g i)) 0 / (L:ℝ)^3 := by
  have hl : 0 < L := by omega
  exact ⟨fun _ h he => ⟨lifted hv.le hg h he i,turns _ _ _⟩,cos_characteristic hl hv.le hg i,
    all_split hv.le hg i L,twist_response hl hv hg i⟩

theorem exchange_mass {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    (∀ L : ℕ, 3 ≤ L → ∑ k ∈ range (L^3), tail v g k L =
      1 + (((L^3:ℕ):ℝ)-1) * P₂ v g L) ∧
    (∀ k L : ℕ, 3 ≤ L → P₂ v g L ≤ tail v g k L + (k:ℝ)/((L^3:ℕ):ℝ)) ∧
    Tendsto (fun k => liminf (tail v g k) atTop) atTop (𝓝 (θminus v g)) ∧
    Tendsto (fun k => limsup (tail v g k) atTop) atTop (𝓝 (θplus v g)) ∧
    Pminus v g ≤ θminus v g ∧ θminus v g ≤ θplus v g ∧
    limsup (P₂ v g) atTop ≤ θplus v g :=
  ⟨fun _ => tail_sum hv.le hg,fun k _ hl => pair_tail hv.le hg hl k,θminus_limit hv.le hg,θplus_limit hv.le hg,
   pair_le_θ hv.le hg,θ_order hv.le hg,upper_pair_le_θ hv.le hg⟩

theorem weak_phase {v g : ℝ} (hv : 2^45 ≤ v) (hg : g ∈ Set.Icc (1/2^27) (1/2^26)) (i : Axis) :
    (∀ L : ℕ, 3 ≤ L → 161/100 ≤ Y v g i L ∧ Y v g i L ≤ 2) ∧
    161/100 ≤ liminf (Y v g i) atTop ∧ g ∈ sf v i :=
  ⟨fun _ => weak_window hv hg i,weak_limit hv hg i⟩

theorem strong_phase :
    (∀ v ≥ (1:ℝ), ∀ g ≥ (10:ℝ)^19,
      (∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
        (∀ x y : Site L, |oneBody v g x y| ≤ A * Real.exp (-c * (separation x y:ℝ))) ∧
        ∀ i, 0 ≤ Y v g i L ∧ Y v g i L ≤ A * Real.exp (-c * L)) ∧
      ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
    ∃ v₀ C A : ℝ, 2^45 ≤ v₀ ∧ 0 < C ∧ 0 < A ∧ ∀ v ≥ v₀,
      (∀ g ≥ 384*v,
        (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ C * Real.exp (-(k:ℝ)/4)) ∧
          P₂ v g L ≤ 5*C/((L^3:ℕ):ℝ)) ∧
        θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
        ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
      ∀ g ≥ 480*v, ∀ L : ℕ, 3 ≤ L → ∀ i,
        0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
        I v g i L + total v g i L ≤ A * Real.exp (-(L:ℝ)/40) := by
  obtain ⟨b,hb,h⟩ := right_region
  obtain ⟨a,_,f⟩ := frozen_windings
  exact ⟨fun _ hv _ hg => insulating hv hg,
    max b a,C,freezeCost,hb.trans (le_max_left _ _),C_pos,freeze_pos,
    fun v hv => ⟨h v (max_le_iff.mp hv).1,f v (max_le_iff.mp hv).2⟩⟩

theorem logarithmic :
    ∃ v₀ A c d : ℝ, 2^45 ≤ v₀ ∧ 0 < A ∧ 0 < c ∧ 0 < d ∧
      ∀ v ≥ v₀, ∀ g ≥ 2*v/Real.log (9/7),
        (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ A * Real.exp (-c*k)) ∧
          P₂ v g L ≤ (A/(1-Real.exp (-c)))/((L^3:ℕ):ℝ)) ∧
        θplus v g = 0 ∧ θminus v g = 0 ∧ Tendsto (P₂ v g) atTop (𝓝 0) ∧
        (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
          0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
          I v g i L + total v g i L ≤ C * Real.exp (-d * L) := by
  obtain ⟨A,c,a,hA,hc,ha,h⟩ := sharp_right
  obtain ⟨b,d,_,hd,h'⟩ := sharp_windings
  refine ⟨max a b,A,c,d,ha.trans (le_max_left _ _),hA,hc,hd,?_⟩
  intro v hv g hg
  obtain ⟨hv,hb⟩ := max_le_iff.mp hv
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h v hv g hg
  exact ⟨h₁,h₂,h₃,h₄,h₅,h' v hb g hg⟩

theorem three_phases :
    ∃ σ G v₀ p A c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < p ∧ 0 < A ∧ 0 < c ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (macroscopic v) ∧ sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (macroscopic v)) ∧
        (∀ g ∈ Set.Icc (1/2^27) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G, ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
          (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0)) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          ∀ L : ℕ, 3 ≤ L → ∀ k, tail v g k L ≤ A * Real.exp (-c*k) :=
  simultaneous

theorem individual_winding :
    ∃ σ G p c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L ∧
          ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)) ∧
            4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) :=
  common_winding

theorem finite_cycles {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) :
    let x := 1/(1+Real.exp (2*(v*g)+6*v))
    (∀ L : ℕ, 3 ≤ L → tail v g 1 L ≤ 1-x) ∧ θplus v g ≤ 1-x ∧ 1-x < 1 :=
  ⟨fun _ hl => one_mass hl hv hg,incomplete hv hg⟩

theorem short_winding {v g : ℝ} (hv : 0 < v) (hg : 0 ≤ g) :
    let d := 2*(v*g)+6*(v * Real.exp 3)
    0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ shortI v g d i L ∧
      shortI v g d i L ≤ Real.exp (-(L:ℝ)/2) ∧
      I v g i L ≤ (d * (L:ℝ)^2)^2 + Real.exp (-(L:ℝ)/2) :=
  length_restriction hv hg

theorem opposite_winding :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          c*(2*v/g) ≤ retained v g d i L / L ∧
          c*(2*v/g)/(d^2 * (L:ℝ)^3) ≤ balanceProb v g d i L ∧
          0 ≤ I v g i L - retained v g d i L ∧
          I v g i L - retained v g d i L ≤ Real.exp (-(L:ℝ)/2) :=
  exact_balance

theorem fixed_temperature :
    ∃ S v₀ : ℝ, 2048 ≤ S ∧ 2^45 ≤ v₀ ∧
      ∀ v ≥ v₀, ∀ i : Axis,
        1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ 10^19 < 2*v/S ∧
        2*v/S ∈ normal v i ∧ 2*v/S ≤ sSup (macroscopic v) ∧
        sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧ sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
        ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (macroscopic v) := by
  obtain ⟨S,v₀,hs,hv,h⟩ := sharp_T0
  refine ⟨S,v₀,hs,hv,fun v he i => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h v he i
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,fun _ ht =>
    mul_lt_mul_of_pos_left ((h₁.trans_lt h₂).trans_le h₄) ht⟩

theorem normal_intervals :
    ∃ S G A : ℝ, 2048 ≤ S ∧ 1 ≤ G ∧ 0 < A ∧
      (∀ i, (∀ v, MeasurableSet (normal v i)) ∧
        Tendsto (fun v => volume.real (normal v i ∩ Set.Icc 0 (2*v/S)) / (2*v/S))
          atTop (𝓝 1)) ∧
      ∀ B ≥ S, ∃ v₀ c p : ℝ, 2^45 ≤ v₀ ∧ 0 < c ∧ 0 < p ∧
        ∀ v ≥ v₀, 2*G ≤ 2*v/B ∧ ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
          p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
          (∀ᶠ L : ℕ in atTop, 31/32 ≤ tail v g (L^2) L ∧
            ∀ i, c*(2*v/g) ≤ I v g i L / L ∧ J v g i L / L ≤ -(c*(2*v/g)/2) ∧
              0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) := by
  obtain ⟨S,hS,h,density⟩ := T0a
  exact ⟨S,G,windCost,hS,G_one,windCost_pos,density,h⟩

theorem common_mass :
    ∃ σ G v₀ : ℝ, 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧
      (∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ), 31/32 ≤ tail v g (L^2) L) ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧ ∀ g ∈ Set.Icc G (2*v/σ),
        31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
        ∀ i, Yplus v g i = 0 ∧ Tendsto (Y v g i) atTop (𝓝 0) :=
  open_mass

theorem logarithmic_mass :
    ∃ (σ G v₀ : ℝ) (A : ℕ), 2048 ≤ σ ∧ 1 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < A ∧
      (∀ v ≥ v₀, 2*G ≤ 2*v/σ) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc G (2*v/σ),
        let d := A * (Nat.log 2 L + 1)
        31/32 ≤ tail v g (L^3 / d) L ∧ 31 / (64 * (d:ℝ)) ≤ P₂ v g L :=
  log_window

theorem cooling (i : Axis) :
    Tendsto (fun v => sSup (macroscopic v) / sSup (sf v i)) atTop atTop :=
  phase_ratio i

theorem ideal_endpoint {v : ℝ} (hv : 2^45 ≤ v) :
    Summable (idealTerm v) ∧ 31/32 ≤ idealMass v ∧ idealMass v < 1 ∧
    θminus v 0 = idealMass v ∧ θplus v 0 = idealMass v ∧
    (∀ k, Tendsto (tail v 0 k) atTop (𝓝 (1 - ∑ j ∈ range k, idealTerm v j))) ∧
    (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun L => (k L:ℝ) / ((L^3:ℕ):ℝ)) atTop (𝓝 0) →
      Tendsto (fun L => tail v 0 (k L) L) atTop (𝓝 (idealMass v))) ∧
    Tendsto (fun L : ℕ => tail v 0 (L^2) L) atTop (𝓝 (idealMass v)) ∧
    Tendsto (P₂ v 0) atTop (𝓝 (idealMass v ^ 2 / 2)) ∧ 0 ∈ macroscopic v ∧
    ∀ i, 0 ∈ sf v i ∧ Tendsto (Y v 0 i) atTop (𝓝 (2 * idealMass v)) ∧
      (∀ L, J v 0 i L = 0 ∧ I v 0 i L = total v 0 i L) ∧
      Tendsto (fun L : ℕ => I v 0 i L / L) atTop (𝓝 (2*v*idealMass v)) :=
  Bose.endpoint hv

theorem macroscopic_winding :
    ∃ σ G c ρ : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < ρ ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        let s := 2*v/g
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ᶠ L : ℕ in atTop, ∀ i,
          let q := c*s*L*ρ
          3*c*s ≤ macroI v g ρ i L / L ∧
          c*s ≤ macroKept v g d ρ q i L / L ∧
          c*s/(d^2 * (L:ℝ)^3) ≤ macroProb v g d ρ q i L :=
  large_balanced

theorem winding_probability :
    ∃ S : ℝ, 2048 ≤ S ∧ ∀ B ≥ S, ∃ v₀ ρ c p : ℝ,
      2^45 ≤ v₀ ∧ 0 < ρ ∧ 0 < c ∧ 0 < p ∧
      (∀ v ≥ v₀, 10^19 ≤ 2*v/B) ∧
      ∀ᶠ L : ℕ in atTop, ∀ v ≥ v₀, ∀ g ∈ Set.Icc (2*v/B) (2*v/S),
        let d := 2*(v*g)+6*(v * Real.exp 3)
        ∀ i, p ≤ macroProb v g d ρ (c*(2*v/g)*L) i L :=
  uniform_chance

theorem ordinary_mass {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
      Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g :=
  ordinary_limits hv hg

theorem moving_cutoff :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ p : ℕ, 0 < p ∧ ∀ᶠ L : ℕ in atTop, (k L)^p * L ≤ (L^3)^p) →
          Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) :=
  square_mass

theorem strong_concentration {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    limsup (P₂ v g) atTop ≤ (θminus v g)^2 ∧
    ∀ k : ℕ, Tendsto (fun L => ∑ π : Perm L, law v g π * (fraction k π - tail v g k L)^2)
      atTop (𝓝 0) :=
  self_average hv hg

theorem moving_concentration :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ p : ℝ, 0 < p →
          Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
            atTop (𝓝 0)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ q : ℕ, 0 < q ∧ ∀ᶠ L : ℕ in atTop, (k L)^q * L ≤ (L^3)^q) →
          ∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
              atTop (𝓝 0) :=
  concentrated_wedge

theorem pair_half_bound :
    ∃ σ G p : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        p ≤ Pminus v g ∧ limsup (P₂ v g) atTop ≤ (θminus v g)^2/2 :=
  two_sides

theorem pair_limit :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        961/2048 ≤ Pminus v g ∧
        Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) :=
  exact_pair_limit

theorem successor_limit :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ r : ℕ, ∀ τ : Equiv.Perm (Fin r),
          Tendsto (nextLaw v g τ) atTop (𝓝 ((θminus v g)^r / r.factorial)) :=
  uniform_reading

theorem ranked_limit :
    (∀ L : ℕ, 0 < L → ∀ π : Perm L, Antitone (ranked π) ∧
      (∀ i, 0 ≤ ranked π i) ∧ HasSum (ranked π) 1) ∧
    (∀ᵐ u ∂PD3.sticks, HasSum (PD3.pd u) 1) ∧
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ p : ℝ, ∀ hp : 1 < p,
          (∀ L : ℕ, ∀ π : Perm L, Memℓp (ranked π) (ENNReal.ofReal p)) ∧
          (∀ u : PD3.Sticks, Memℓp (fun i => θminus v g * PD3.pd u i) (ENNReal.ofReal p)) ∧
          RankLimit v g p hp :=
  pd_wedge

theorem ordinary_separation :
    ∃ σ G v₀ c A B b d : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧
      0 < c ∧ 0 < A ∧ 0 < B ∧ 0 < b ∧ 0 < d ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ 0 ≤ sSup (positiveLimit (fun g => Y v g i)) ∧
          sSup (positiveLimit (fun g => Y v g i)) ≤ sSup (sf v i) ∧
          sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (positiveLimit (P₂ v)) ∧
          sSup (positiveLimit (P₂ v)) ≤ sSup (macroscopic v) ∧
          sSup (macroscopic v) ≤ sSup (ordinaryCycles v) ∧
          sSup (ordinaryCycles v) = sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (positiveLimit (P₂ v))) ∧
        (∀ g ∈ Set.Icc (2^18/v) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G,
          (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
            Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g ∧
            ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
          Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) ∧ 961/2048 ≤ Pminus v g ∧
          (∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
              atTop (𝓝 0)) ∧
          (∀ p : ℝ, ∀ hp : 1 < p, RankLimit v g p hp) ∧
          (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ I v g i L / L ∧
            J v g i L / L ≤ -(c*(2*v/g)) ∧ 4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
            0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1))) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          (∀ L : ℕ, 3 ≤ L → (∀ k, tail v g k L ≤ B * Real.exp (-b*k)) ∧
            P₂ v g L ≤ (B/(1-Real.exp (-b)))/((L^3:ℕ):ℝ)) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 19 ≤ L → ∀ i,
            0 ≤ I v g i L ∧ 0 ≤ total v g i L ∧
            I v g i L + total v g i L ≤ C * Real.exp (-d * L) :=
  strong_separation

theorem leg_moment (L : ℕ) {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Label L) :
    ∃ x : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h *
      Real.exp (3 * ∑ a, (h.2.2 a).elim (0:ℝ) fun p =>
        if p.2 ∈ ({i} : Finset (Label L)) then 1 else 0)) x ∧
      x ≤ 2 * Real.exp (2*(v*g) + 6*(v * Real.exp 3)) :=
  ⟨Kernel.legCost v g i,Kernel.leg_series v g i,Kernel.leg_bound hv hg i⟩

theorem subballistic_winding :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∀ i : Axis,
        (∀ᶠ L : ℕ in atTop, c * (2*v/g) ≤ I v g i L / L) ∧
        Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^4) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^4) atTop (𝓝 0) :=
  slow_cycles

theorem cycle_length_law :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ φ : ℝ → ℝ, Continuous φ →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, ((C.card:ℝ)/(L^3:ℕ)) * φ ((C.card:ℝ)/(L^3:ℕ))) atTop
              (𝓝 ((1-θminus v g) * φ 0 + ∫ x in (0:ℝ)..θminus v g, φ x))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L ≥ M, ∀ k ≥ M,
          |tail v g k L - max (θminus v g - (k:ℝ)/(L^3:ℕ)) 0| < ε) ∧
        (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          Tendsto (fun L => (k L:ℝ)/(L^3:ℕ)) atTop (𝓝 0) →
            Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) ∧
            ∀ p : ℝ, 0 < p →
              Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
                atTop (𝓝 0)) ∧
        ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ θminus v g →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, if (C.card:ℝ)/(L^3:ℕ) ∈ Set.Ioc a b then (1:ℝ) else 0)
            atTop (𝓝 (Real.log (b/a))) :=
  full_lengths

theorem nonanalytic_edges :
    ∃ v₀ : ℝ, 2^45 ≤ v₀ ∧ ∀ v ≥ v₀, ∀ i : Axis,
      sSup (sf v i) < sSup (macroscopic v) ∧
      sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
      ¬ AnalyticAt ℝ (fun g => Yplus v g i) (sSup (sf v i)) ∧
      ¬ AnalyticAt ℝ (Pminus v) (sSup (macroscopic v)) ∧
      ¬ AnalyticAt ℝ (θplus v) (sSup (infiniteCycles v)) :=
  separated_singularities

theorem current_bound (L : ℕ) [NeZero L] {v g : ℝ} (hv : 0 ≤ v) (hg : 0 ≤ g)
    (q : Event L → ℝ) (hz : q none = 0)
    (ho : ∀ x i j, q (some ((x,i,false),j)) = -q (some ((x,i,true),j))) :
    (∃ m : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h * (∑ a, q (h.2.2 a)) ^ 2) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * ∑ e, ∑ j, q (some (e,j)) ^ 2) ∧
    ∀ S : Subgroup (Perm L), ∃ m : ℝ,
      HasSum (fun n => ∑ r : S, ∑ x : Config L, ∑ w : Word L n,
        mass v g (r.val,x,w) * (∑ a, q (w a)) ^ 2) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * (∑ e, ∑ j, q (some (e,j)) ^ 2) * ∑ r : S, law v g r.val :=
  ⟨Current.whole hv hg (Current.orientation hz ho),
    fun S => Current.estimate S hv hg (Current.orientation hz ho)⟩

theorem current_laplace {v g : ℝ} (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ z : Edge L → ℝ,
      (∀ x i, z (x,i,false) = -z (x,i,true)) → v * ∑ e, z e ^ 2 ≤ 1 →
      ∃ m : ℝ, HasSum (fun n => ∑ h : History L n, mass v g h *
        Real.exp (∑ a, (h.2.2 a).elim 0 fun p => z p.1)) m ∧
          m ≤ Real.exp (C * (v * ∑ e, z e ^ 2)) :=
  Current.exponential hv hg

theorem winding_exponent :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis,
          Tendsto (fun L : ℕ => Real.log (I v g i L) / Real.log L) atTop (𝓝 1) ∧
          Tendsto (fun L : ℕ => Real.log (-J v g i L) / Real.log L) atTop (𝓝 1) ∧
          ∀ δ : ℝ, 0 < δ →
            Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) :=
  exponent_one

theorem winding_square :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, (c*(2*v/g)*L)^2 ≤ I v g i L ^ 2 ∧
          I v g i L ^ 2 ≤ I2 v g i L ∧ I2 v g i L ≤ (L:ℝ)^2 * (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => Real.log (I2 v g i L) / Real.log L) atTop (𝓝 2) :=
  squared_result

theorem winding_localization :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ ρ ≥ (0:ℝ), ∀ i,
          0 ≤ (I v g i L - macroI v g ρ i L) / L ∧
          (I v g i L - macroI v g ρ i L) / L ≤ (Nat.log 2 L:ℝ)^a * ((Real.sqrt L)⁻¹ + ρ)) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ L in atTop, 0 ≤ ρ L) →
          Tendsto (fun L : ℕ => (Nat.log 2 L:ℝ)^a * ρ L) atTop (𝓝 0) → ∀ i,
          Tendsto (fun L : ℕ => (I v g i L - macroI v g (ρ L) i L) / L) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => macroI v g (ρ L) i L / I v g i L) atTop (𝓝 1) :=
  localized_result

theorem winding_linear :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ A : ℝ, 0 < A ∧
        ∀ᶠ L : ℕ in atTop, ∀ i : Axis, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ A :=
  linear_result

theorem winding_limit :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          Tendsto (Y v g i) atTop (𝓝 0) :=
  profile_response

end Sweep
