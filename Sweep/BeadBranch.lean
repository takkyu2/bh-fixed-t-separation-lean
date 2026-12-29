module

public import Sweep.FoldBudget
public import Sweep.BeadShrink
public import Sweep.CurrentStock
public import Sweep.LegBranch

/-! # Uniform control of the marked mass and the signed comparison -/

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

set_option maxHeartbeats 2000000 in
theorem bead_branch {s' v G : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm : MeshSize s' r w m)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q) (hrows : 2*(C+S) ≤ M)
    (hopt : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hj : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hf : Base ℓ g M C S ε) (hr : r ≤ 1)
    (hsr : Short.boosted r ≤ Mott.strength) (hv : 1 ≤ v) (hG : 10^19 ≤ G)
    (hρ : r = G⁻¹) (hy : beta s' r = v*G) (hG₀ : Sweep.G ≤ G) (hx₀ : 2048 ≤ 2*v/G) :
    ∃ a : ℕ, ∀ᶠ L : ℕ in atTop, ∀ H₀ : ℕ, (Nat.log 2 L)^(a+2) ≤ H₀ → H₀^2400 ≤ L →
      ∀ K ≥ L^3, ∀ i t' β e', t' ∈ Set.Icc (0:ℝ) 1 → |β| ≤ 1 → ∀ᶠ n in atTop,
        MeshLaw.beadEnergy T E L K n (Resolvent.Window.coarse L H₀) i t' β e' / (L:ℝ)^3 -
          BeadLaw.expected L G⁻¹ (v*G) i t' β e' / (L:ℝ)^3 ≤
            Resolvent.Bead.overhead L e' * ((Nat.log 2 L:ℝ)^a / H₀) + 3*(Nat.log 2 L:ℝ)⁻¹ := by
  let p : Wind.Scale.Parameters := ⟨H,ℓ.b,g,m,κ,N,M⟩
  have hp := T.mesh.pos
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  obtain ⟨C₁,hc₁,hg₁⟩ := Tags.uniform_growth hv hG
  have hG' : 0 < G := by linarith
  obtain ⟨e,a,hp'⟩ := p.ready_fourth v C₁
  obtain ⟨a',he'⟩ := p.error_poly v C₁ e
  refine ⟨a',?_⟩
  filter_upwards [hf.growing N hd hp hr,eventually_ge_atTop 3,eventually_ge_atTop (3*H),hp',hg₁,
    raise_z he',Wind.Full.constant_small hG₀ hx₀,eventually_ge_atTop (2^4096:ℕ)]
    with L hbox hL hH hpaid hg' herror hsmall hlog
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) ℓ.width).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hl : 0 < L := by omega
  have h := hpaid _ hc.high
  have hκ := (hc.time_fits h.weeks).trans
    (Nat.pow_le_pow_right (ℓ.resize hh).base_pos hc.short_rings.height)
  have hb := p.gate_bounds (Λ := ℓ.resize hh) hc rfl h.outer h.area h.fees
  have htime := p.adequate (Λ := ℓ.resize hh) hc h.fees h.long (by linarith only [h.load])

  have hrm := p.new_room (Λ := ℓ.resize hh) hc rfl h.fees
  have ht := p.rare (Λ := ℓ.resize hh) hc hf.grant hf.tiny h.fees
  have ha : 1 ≤ Scale.threshold Z := by
    have := hc.pos
    unfold Scale.threshold depth
    change 0 < _
    positivity
  intro H₀ hrate hroom K hcap i t' β e' ht' hβ
  let : NeZero K := ⟨(lt_of_lt_of_le (by positivity : 0 < L^3) hcap).ne'⟩
  obtain ⟨hwin,hi,hfee⟩ := p.error_window (zero_le_one.trans hv)
    (Nat.le_log_of_pow_le (by decide) hlog) (herror _ hc.high) (base_log hc) hrate hroom
  have hQ := p.traffic_eq (Λ := ℓ.resize hh) hc e
  rw [← hQ] at htime hwin hfee
  have hz' : 4096 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) hlog
  have hz'' := (Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 L) (by omega : 2 ≤ a'+2)).trans hrate
  have h₁ := MeshLaw.bead_limit T E hm hsr hL hκ ⟨ℓ.width,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize ho hh) hext hrows hopt hj (hs.resize hh) (hf.costs hh hc hx) hrm hb
    ht htime hwin le_rfl (Nat.div_le_self _ _) hi ha le_rfl hv hG' hρ hy hc₁.le hg' hcap i (hsmall i)
    hz' hz'' ht' hβ e'
  filter_upwards [h₁] with n hn
  rw [← sub_div]
  exact bead_shrink hwin (zero_le_one.trans hv)
    (p.controlled_defect (Λ := ℓ.resize hh) hc hf.grant hf.tiny h) hfee hn

end Mott.Profile
