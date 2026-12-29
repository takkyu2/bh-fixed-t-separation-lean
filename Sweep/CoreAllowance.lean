module

public import Sweep.CoreBudget
public import Sweep.LogArea

/-! # Separating the strip width from the permitted missing fraction -/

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
variable {a : ℕ}

omit [NeZero L] in
theorem precise_loss {k : ℕ} (ha : 0 < a) (he : 1 ≤ (a:ℝ)*ε)
    (hc : Climb ℓ g u z L)
    (hm : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1))
    (hk : k*(a * logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3) :
    (↑(k*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space ≤ ε := by
  have hx := log_loss (M:=M) (k:=a*k) hc hm (by convert hk using 1; ring)
  rw [Nat.mul_assoc,Nat.cast_mul,mul_div_assoc] at hx
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr ha : (0:ℝ) < a)).mp
    (hx.trans (le_trans (by norm_num) he))

omit [NeZero L] in
theorem precise_risk
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    ℓ.risk 0 (Wind.price L) (ε^15) ≤ 6*ε := by
  have hp : ε^15 ≤ ε := pow_le_of_le_one e.grant.le (e.tiny.trans (by norm_num)) (by decide)
  have hx := (small_weaken hc.one (by decide : 1 ≤ 2000))
  rw [pow_one] at hx
  rw [Layout.risk,pow_zero,pow_one]
  change ℓ.price (2*Catalogue.comparison*(L:ℝ)^2) _ + _ ≤ _
  linarith only [hc.price_le e,hx,e.tail,hp]

theorem precise_area {k : ℕ}
    (ha : 0 < a) (heps : 1 ≤ (a:ℝ)*ε)
    (hkp : 0 < k) (hk : k*(a * logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3)
    (hcap : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1)) (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hw : (ℓ.B:ℝ) ≤ ε*H)
    (B : StripPanel ℓ N M C S ε (Wind.price L) P.law)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    1-14*ε ≤ traceMass (cubicMesh L (m+1) (n+1) r 0 w) k /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) := by
  have hsc := B.log_budget hw (Nat.zero_le _) hkp
  have htail := mass_scarcity P ℓ k
  rw [adjust] at htail
  exact le_trans (by linarith only [precise_risk hc e,hsc,precise_loss ha heps hc hcap hk]) htail

set_option maxHeartbeats 800000 in
theorem precise_lower [NeZero (3*H)] {k : ℕ}
    (ha : 0 < a) (heps : 1 ≤ (a:ℝ)*ε)
    (hkp : 0 < k) (hk : k*(a * logFee H M ℓ.b * (Nat.log 2 L + 1)) ≤ L^3)
    (hcap : ℓ.capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1)) {s' : ℝ} {l₀ : ℕ}
    (T : Timing s r q V Q b d l₀ w) (hsub : l₀ ≤ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) (hw : (ℓ.B:ℝ) ≤ ε*H)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε 1) :
    1-14*ε ≤ tail L r (beta s' r) k := by
  rw [hm'.length]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (mesh_tail (by omega) (m+1) k r 0 w T.mesh.pos.le (by linarith only [T.mesh.lower])) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1)] with n hn hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  exact precise_area ha heps hkp hk hcap P hw (StripPanel.actual P le_rfl hP hp T hsub hK hL hn (by omega)
    garden hz ho hext hrows hh he hs hb) hc e

end Mott.Marked
