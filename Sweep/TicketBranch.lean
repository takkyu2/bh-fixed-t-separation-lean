module

public import Sweep.TicketPeriod

/-! # A split-merge inequality at every fixed point of the full strong-coupling wedge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule

theorem enough_cubes {H : ℕ} (ℓ : Layout H) (l k : ℕ) {r δ Z : ℝ}
    (hr : 0 < r) (hd : 0 < δ) (hZ : 1 ≤ Z) :
    ∀ᶠ L : ℕ in atTop, ∀ {n d : ℕ} (h : n ≤ d), l ≤ (ℓ.resize h).d →
      ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * (ℓ.resize h).space →
      fitsCubes L (ℓ.resize h) l k r δ Z := by
  have hs := ℓ.side_pos l
  have hc := coverCost_pos ℓ.base_pos
  obtain ⟨u,hu,he⟩ := area_room (a := 6*ℓ.sideAt l) (M := ℓ.sideAt l ^ 3)
    hr hd hZ (mul_pos hc (pow_pos (Nat.cast_pos.mpr hs) 3)) (by positivity) (by positivity) k
  filter_upwards [he] with L hL
  intro n d h hl hp
  refine ⟨u,hu,hL (Fintype.card ((ℓ.resize h).Index l)) (hp.trans_eq ?_)⟩
  rw [← count_tiles hl]
  change coverCost ℓ.b * (_ * (ℓ.sideAt l:ℝ)^3) = _
  ring

set_option exponentiation.threshold 200000

open Wind
variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}


set_option maxHeartbeats 1800000 in
theorem budget_branch {s' : ℝ} {η Z' b₀ : ℝ} {C₀ : ℕ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hη : 0 < η) (hZ' : 1 ≤ Z') (hC : 0 < C₀) (hb₀ : 0 ≤ b₀) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, thermal_bound L C₀ k r (beta s' r) (coverCost ℓ.b) b₀ η Z' := by
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  obtain ⟨w₀,hw₀⟩ := exists_nat_gt (1/η)
  obtain ⟨L₀,u₀,Z₀,d₀,hh₀,hc₀,hx₀⟩ :=
    (hf.growing (κ+w₀) hd hp hr).exists
  have hκ : κ+1 ≤ Z₀ := by have := hx₀.rows; omega
  have hsmall : 1/(Z₀:ℝ) ≤ η := by
    rw [div_le_iff₀ hc₀.realpos,mul_comm]
    exact (div_le_iff₀ hη).mp (hw₀.le.trans (Nat.cast_le.mpr (by have := hx₀.rows; omega)))
  have hcubes := enough_cubes ℓ (204*u₀) k hp hη hZ'
  filter_upwards [hf.growing (Z₀+1) hd hp hr,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H),eventually_ge_atTop (2*k),
    hcubes] with L hbox hL hH hlong hfit
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hz : Z₀ ≤ Z := by have := hx.rows; omega
  have hfx := hfit hh (prior_cut hc₀ hc hz) hc.mass
  exact prior_budget T E hm hL ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx)
    hc₀ ((weaken_extra hx₀).resize hh₀) hc ((weaken_extra hx).resize hh)
    hz hκ hfx hsmall (zero_lt_one.trans_le hZ') hb₀ hC
    (hlong.trans (Nat.le_mul_self L |>.trans_eq (sq L).symm))

end Mott.Marked
