module

public import Sweep.StripBill

/-! # The voltage cost of tracking one interior row -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

theorem follow_row (ho : StripOrder B E α) (hw : Observed (D.service α) D.c f i₀ word V)
    (hf : ∀ q, Interior q 2 → D.nearbyLabel E b H δ s (f q))
    (hu : Interior u (V+2)) (hh : D.placed α b (i₀,0) (f u))
    (hd : 0 ≤ ρ) (ht : 2*D.localBill b H s ≤ ρ^2) (l : Fin (N+1)) :
    D.placed α b (i₀,l) (f (ride (word.take l.val) u)) ∧
    |D.rowVoltage α b δ (i₀,0) (f u) - D.rowVoltage α b δ (i₀,l) (f (ride (word.take l.val) u))| ≤
      (encounters (word.take l.val) u : ℝ)*ρ := by
  have hu' (l : Fin (N+1)) := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  induction l using Fin.induction with
  | zero =>
    simpa only [Fin.val_zero,List.take_zero,ride,Perm.one_apply,encounters,sub_self,
      abs_zero,Nat.cast_zero,zero_mul,le_refl,and_true] using hh
  | succ l ih =>
    have hn : l.castSucc.val < word.length := by rw [hw.len]; exact l.castSucc.isLt
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    have h₂ : serial ((i₀,l.castSucc) : Stamp N M) + 1 = serial ((i₀,l.succ) : Stamp N M) := by
      simp [serial_val]; omega
    have he := congrArg Prod.snd ((hw.move _ hu).step l)
    have ha := hu' l.castSucc
    have hb := hu' l.succ
    have hz : D.placed α b (i₀,l.succ) (f (ride (word.take l.succ.val) u)) ∧
        |D.rowVoltage α b δ (i₀,l.castSucc) (f (ride (word.take l.castSucc.val) u)) -
        D.rowVoltage α b δ (i₀,l.succ) (f (ride (word.take l.succ.val) u))| ≤
        (toll word[l.castSucc.val].1 (ride (word.take l.castSucc.val) u):ℝ)*ρ := by
      unfold Chime.toll
      split
      next hm =>
        obtain ⟨j,hj⟩ := (hw.gate _ hn _ hu).mp hm
        obtain ⟨hr,hg⟩ := D.post_gate ho h₂ ha.clear hb.clear ih.1 hj he
        refine ⟨hr,?_⟩
        rw [Nat.cast_one,one_mul,← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hd]
        exact Real.sqrt_le_sqrt (hg.trans ((D.charged ho ha hj).trans
          ((le_mul_of_one_le_left (D.bill_pos _ _ _) (by norm_num : (1:ℝ) ≤ 2)).trans ht)))
      next hm =>
        obtain ⟨hr,hg⟩ := D.undisturbed ho h₂ ha.clear ih.1
          (not_exists.mp (mt (hw.gate _ hn _ hu).mpr hm)) he
        dsimp only [person] at hg
        exact ⟨hr,by rw [hg,sub_self,abs_zero,Nat.cast_zero,zero_mul]⟩
    refine ⟨hz.1,?_⟩
    conv_rhs => rw [h₁,encounters_take _ _ hn,Nat.cast_add,add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih.2 hz.2)

theorem row_drift (ho : StripOrder B E α) (hw : Observed (D.service α) D.c f i₀ word V)
    (hf : ∀ q, Interior q 2 → D.nearbyLabel E b H δ s (f q))
    (hu : Interior u (V+2)) (hh : D.placed α b (i₀,0) (f u))
    (hd : 0 ≤ ρ) (ht : 2*D.localBill b H s ≤ ρ^2) (l : Fin (N+1)) :
    D.placed α b (i₀,l) (f (ride (word.take l.val) u)) ∧
    |D.rowVoltage α b δ (i₀,0) (f u) - D.rowVoltage α b δ (i₀,l) (f (ride (word.take l.val) u))| ≤
      V*ρ := by
  have he := D.follow_row ho hw hf hu hh hd ht l
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((hw.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact Chime.charge _ _))) hd)⟩

end Mott.Wind.Signal

