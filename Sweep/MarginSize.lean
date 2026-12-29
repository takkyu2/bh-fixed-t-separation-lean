module

public import Sweep.MarginFilled

/-! # A polynomial comparison window with arbitrarily deep padding -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags Book Catalogue
variable {R J L M K n m d : ℕ} [NeZero L] [NeZero M] [NeZero K] {τ : Type}
  {hl : width R ≤ L} {hm : width R ≤ M} {hk : 2 ≤ K} {cal : Calendar τ m d}
  {f : Survey R K n m → ℝ} {u : Site L} {h h' r t : ℝ}

open Bands
variable {a : ℕ} {β : ℝ}
set_option exponentiation.threshold 200000


theorem margin_power (ha : 5 ≤ a) (hm : m+1 ≤ a) (hd : R ≤ a^6006)
    (hr : reserveCost m β ≤ a) (hc : margin m β ≤ a) :
    marginCost m R (gapSize a) (blockSize a) β * (a:ℝ)^1000 ≤ 4 := by
  have h₁ := root_power ha hm hd hr
  have h₂ := pair_power ha hm hd
  have h₃ : margin m β * (a:ℝ)^1000 ≤ (a:ℝ)^20000 := by
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (a:ℝ)^1000)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a by omega)) (by decide)
  have he := (mul_le_mul_of_nonneg_left h₃ (pairSlack_pos m R (gapSize a)).le).trans h₂
  rw [← mul_assoc,mul_comm (pairSlack _ _ _)] at he
  rw [marginCost,add_mul,mul_assoc,mul_assoc (2:ℝ) (margin m β * _)]
  linarith only [he,h₁]

omit [NeZero L] in
theorem margin_width (ha : 5 ≤ a) (hd : R ≤ a^6006) (hl : a^100000 ≤ L) :
    width R ≤ L ∧ R ≤ gapSize a ∧ width (2*gapSize a+1) ≤ L ∧
      2*width (3*blockSize a+R) ≤ L := by
  have hi (i j : ℕ) (hij : i ≤ j) := Nat.pow_le_pow_right (by omega : 0 < a) hij
  refine ⟨(close_width ha hd).trans ((hi _ _ (by decide)).trans hl),
    hd.trans (hi _ _ (by decide)),?_,?_⟩
  · have hu : 2 * gapSize a + 1 ≤ a^30001 :=
      le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (close_width ha (le_refl (a^30000)))
    exact (close_width ha hu).trans ((hi _ _ (by decide)).trans hl)
  have hb : 3 * blockSize a + R ≤ a^60001 := by
    rw [show 60001 = 60000+1 from rfl,pow_succ']
    have h' := hd.trans (hi _ 60000 (by decide))
    exact le_trans (b := 5*a^60000) (by unfold blockSize; omega) (Nat.mul_le_mul_right _ ha)
  refine le_trans ?_ ((hi 60003 _ (by decide)).trans hl)
  rw [show 60003 = 60002+1 from rfl,pow_succ']
  exact Nat.mul_le_mul (by omega) (close_width ha hb)

end Mott.Spatial
