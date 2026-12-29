module

public import Sweep.HarborSurface

/-! # Choosing all observation radii before choosing either large box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Patch Spatial Spatial.Bands Viewer
open scoped Fin.NatCast
set_option exponentiation.threshold 250000000000
variable {p C J L M l k h q m j t a R o e : ℕ} {ε δ η c T ξ σ w : ℝ}
variable {Ω : Type} {F : Filter Ω} {f g : Ω → ℕ}


theorem choose_cube (m o : ℕ) (w c : ℝ) (hη : 0 < η) :
    ∃ q, ∀ L ≥ q^100000, cubeReady m o q L w c η := by
  have he := (tendsto_const_nhds (x:=4*c)).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨q,hq,ho,hc⟩ := ((wide_eventually 0 0 m w 1).and
    ((eventually_ge_atTop o).and (he.eventually (gt_mem_nhds hη)))).exists
  exact ⟨q,fun L hL => ⟨hq.base,hq.steps,
    ho.trans (Nat.le_self_pow (by decide) _),hq.cost,hL,hc.le⟩⟩

theorem choose_test (a C m j : ℕ) (w c : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ t, Wide a C m w 5000000 t ∧ j ≤ t ∧
      2*c*badRate t ≤ η ∧ badRate t + badRate t < ε := by
  have h₁ := badRate_zero.const_mul (2*c)
  have h₂ := badRate_zero.add badRate_zero
  rw [mul_zero] at h₁
  rw [add_zero] at h₂
  obtain ⟨t,ht⟩ := ((wide_eventually a C m w 5000000).and
    ((eventually_ge_atTop j).and ((h₁.eventually (gt_mem_nhds hη)).and
      (h₂.eventually (gt_mem_nhds hε))))).exists
  exact ⟨t,ht.1,ht.2.1,ht.2.2.1.le,ht.2.2.2⟩

theorem choose_film (a C m R : ℕ) (w : ℝ) (ht : badRate t + badRate t < ε) :
    ∃ e, Wide a C m w 1 e ∧ R ≤ e^6006 ∧ matchRate t e ≤ ε := by
  have he := transfer_zero.const_add (badRate t + badRate t)
  rw [add_zero] at he
  obtain ⟨e,h₁,h₂,h₃⟩ := ((wide_eventually a C m w 1).and
    ((eventually_ge_atTop R).and (he.eventually (gt_mem_nhds ht)))).exists
  exact ⟨e,h₁,h₂.trans (Nat.le_self_pow (by decide) _),h₃.le⟩

end Mott.Scene.Trial
