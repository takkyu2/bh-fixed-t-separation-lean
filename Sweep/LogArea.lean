module

public import Sweep.LogShadow

/-! # A volume divided by a logarithm at every fixed exchange time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096
omit [NeZero L] in
theorem log_loss {k : ℕ}
    (hc : Climb ℓ g u z L)
    (hm : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1))
    (hk : k*(logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3) :
    (↑(k*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space ≤ 1/1024 := by
  have hx : 1024*(k*(shadowFee H M*ℓ.capacity)) ≤ (ℓ.sideAt ℓ.d)^3 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.mul_pos (by decide : 0 < 6) ℓ.base_pos) 3)
    rw [← mul_pow (6*ℓ.b) (ℓ.sideAt ℓ.d)]
    refine le_trans ?_ (hk.trans (Nat.pow_le_pow_left hc.wide 3))
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hm)))).trans_eq ?_
    unfold logFee; ring
  rw [div_le_div_iff₀ ℓ.space_pos (by norm_num),one_mul,mul_comm]
  unfold Layout.space
  exact_mod_cast hx

theorem log_area {k : ℕ}
    (hkp : 0 < k) (hk : k*(logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3)
    (hcap : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1)) (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hw : 2048*ℓ.B ≤ H)
    (B : StripPanel ℓ N M C S ε (Wind.price L) P.law)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ traceMass (cubicMesh L (m+1) (n+1) r 0 w) k /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) := by
  have hsc := B.log_scarce hw (Nat.zero_le _) hkp
  have ha := mass_scarcity P ℓ k
  rw [adjust] at ha
  have hr := hc.risk_zero e
  change ℓ.risk 0 (Wind.price L) (ε^15) ≤ _ at hr
  exact le_trans (by linarith only [hr,hsc,e.tiny,log_loss hc hcap hk]) ha

set_option maxHeartbeats 800000 in
theorem log_lower [NeZero (3*H)] {k : ℕ}
    (hkp : 0 < k) (hk : k*(logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3)
    (hcap : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1)) {s' : ℝ} {l₀ : ℕ}
    (T : Timing s r q V Q b d l₀ w) (hsub : l₀ ≤ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) (hw : 2048*ℓ.B ≤ H)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    31/32 ≤ tail L r (beta s' r) k := by
  rw [hm'.length]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (mesh_tail (by omega) (m+1) k r 0 w T.mesh.pos.le (by linarith only [T.mesh.lower])) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1)] with n hn hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  exact log_area hkp hk hcap P hw (StripPanel.actual P le_rfl hP hp T hsub hK hL hn (by omega)
    garden hz ho hext hrows hh he hs hb) hc e

end Mott.Marked
