module

public import Sweep.LaunchFee

/-! # An exchange-time bound uniform down to zero -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable {b d : ℕ}

theorem slots (hd : d ≤ m) :
    ∃ J : Finset (Fin (m+1)), 0 ∉ J ∧ (∀ j ∈ J, room d j) ∧ Jᶜ.card = d+1 := by
  let j : Fin (m+1) := ⟨m-d,by omega⟩
  refine ⟨Ioc 0 j,by simp,?_,?_⟩
  · intro i hi
    have hu : i.val ≤ m-d := (mem_Ioc.mp hi).2
    unfold room
    omega
  rw [card_compl,Fin.card_Ioc,Fintype.card_fin]
  simp [j]
  omega

theorem exp_two : Real.exp 2 ≤ 15/2 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

theorem safe_residual (hw : 512 ≤ w) (hr : 0 ≤ r) (hr' : r ≤ strength^3)
    (hd : Real.exp (-(d:ℝ)) ≤ strength^2)
    (ht : ((m+1:ℕ):ℝ)*w*r^2 ≤ 1/384) :
    ((m+1:ℕ):ℝ) * Thin.residual m d r ≤ 3/2048 := by
  let M := ((m+1:ℕ):ℝ)
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hu := strength_pos
  have he : M * Real.exp (-M) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp M]
  have ha : M*r^2 ≤ 1 := by
    unfold M
    linarith only [ht,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((m+1:ℕ):ℝ)*r^2)]
  have h₁ : M * (r/strength)^3 ≤ 1 := by
    rw [div_pow,← mul_div_assoc,div_le_one (by positivity)]
    calc
      _ = (M*r^2)*r := by ring
      _ ≤ _ := (mul_le_of_le_one_left hr ha).trans hr'
  have h₂ : M * ((r/strength)^2 * Real.exp (-(d:ℝ))) ≤ 1 := by
    rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_one (by positivity),← mul_assoc]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le ha).trans hd
  change M * ((Real.exp (-M) + _ + _) / 2048) ≤ _
  linarith only [he,h₁,h₂]

theorem safe_boundary (hm : b ≤ m+1) (hr : 0 ≤ r) (hr' : r ≤ strength)
    (hb : (b:ℝ) * r ≤ strength) :
    b * (7:ℝ) * Thin.intensity m r ≤ 14/2048 := by
  have hu := strength_pos
  have he : (b:ℝ) * Real.exp (-((m+1:ℕ):ℝ)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp ((m+1:ℕ):ℝ),show (b:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast hm]
  have h₁ : b * (r / strength)^2 ≤ 1 := by
    rw [div_pow,← mul_div_assoc,div_le_one (by positivity),sq,sq,← mul_assoc]
    exact mul_le_mul hb hr' hr hu.le
  unfold Thin.intensity
  linarith only [he,h₁]

theorem safe_blink (hn : m ≤ n) (hw : 512 ≤ w) (hu : w ≤ 1024) (hr : 0 ≤ r)
    (hs : r ≤ 1/1000000) :
    12 * ((m+1:ℕ):ℝ) * (w*r)^2 * Real.exp 2 / ((n+1:ℕ):ℝ) ≤ 1/2048 := by
  have h : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have hr' : w*r ≤ 1024*(1/1000000) := mul_le_mul hu hs hr (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 12 * ((n+1:ℕ):ℝ) * (1024*(1/1000000))^2 * (15/2) := by
      have : 0 ≤ w := by linarith
      gcongr
      exact exp_two
    _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) (n+1)]

theorem choose_delay :
    ∃ d : ℕ, 1 ≤ d ∧ Real.exp (-(d:ℝ)) ≤ strength^2 := by
  have h := strength_pos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/strength^2)
  refine ⟨d+1,by omega,?_⟩
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have e := (div_lt_iff₀ (by positivity : 0 < strength^2)).mp hd
  rw [mul_comm]
  refine e.le.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  push_cast
  linarith [Real.add_one_le_exp ((d:ℝ)+1)]

theorem uniform_fee :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ strength ∧ ∃ d : ℕ,
      ∀ r, 0 ≤ r → r ≤ δ → ∀ m : ℕ, d ≤ m → ∀ w, 512 ≤ w → w ≤ 1024 →
      ((m+1:ℕ):ℝ)*w*r^2 ≤ 1/384 → ∀ n : ℕ, m ≤ n → 2048 ≤ n+1 →
      ∀ L K : ℕ, ∀ [NeZero K], 2 ≤ K → ∀ h, Thin L r w h → |h| ≤ 1/8 →
      ∀ x, fee space (fun z => localRate r w h z * Real.exp (cost z))
        ((particles L K n m).objects univ) x ≤ 1/2 := by
  obtain ⟨d,hd,he⟩ := choose_delay
  have hp := strength_pos
  refine ⟨min strength (min (strength^3) (min (1/1000000) (strength/((d+1:ℕ):ℝ)))),
    by positivity,min_le_left _ _,d,?_⟩
  intro r hr hr' m hm w hw hu ht n hn hn' L K inst hk h H hh x
  simp only [le_min_iff] at hr'
  obtain ⟨J,h₀,hJ,hb⟩ := slots hm
  refine (split_fee hk H hh hn' hd (by omega) hJ h₀ x).trans ?_
  rw [hb,Thin.omitted]
  have ha : 24 * Real.exp 2 * (((m+1:ℕ):ℝ)*w*r^2) ≤ 24 * (15/2) * (1/384) := by
    have : 0 ≤ w := by linarith
    gcongr
    exact exp_two
  have hb' : ((d+1:ℕ):ℝ)*r ≤ strength := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr'.2.2.2
  linarith only [ha,safe_residual hw hr hr'.2.1 he ht,
    safe_boundary (Nat.succ_le_succ hm) hr hr'.1 hb', safe_blink hn hw hu hr hr'.2.2.1]

end Mott.Short
