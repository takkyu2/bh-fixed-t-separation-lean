module

public import Sweep.ParcelGram
public import Sweep.ParcelPoint
public import Sweep.StackPanel

/-! # Quantitative data for one spatial comparison -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


structure Plan where
  j : ℕ
  depth : ℕ
  n : ℕ
  r : ℕ
  l : ℕ
  δ : ℝ
  η : ℝ
  t : ℝ
  ξ : ℝ

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack

def Plan.rad (T : Plan) (ℓ : Layout H) := radius ℓ T.j T.n

def Plan.localFee (T : Plan) (ℓ : Layout H) (C : ℕ) :=
  2 * vicinity C (T.rad ℓ) T.η

structure Fit (T : Plan) (ℓ : Layout H) (m M C k : ℕ) : Prop where
  scope : Scope ℓ m T.j T.depth T.n T.r T.l T.δ
  paid : Funds ℓ m M T.j T.n k 4 (T.localFee ℓ C) T.η T.t T.ξ

def Plan.base (T : Plan) (ℓ : Layout H) (m M C a : ℕ) (ε : ℝ) :=
  tariff ℓ m M T.j T.n T.r a T.δ 4 ε (T.localFee ℓ C) T.η T.t T.ξ

def exposure (q : Tip (Site L) p) (R k : ℕ) (A : Weighted (Site L)) :=
  A.eval (fun s => (crowd q.1 R s:ℝ)/k)

def fare (q : Tip (Site L) p) (C a k R : ℕ) (θ : ℝ) (A : Weighted (Site L)) :=
  3 * (50*(strain q C a k θ A + C * exposure q R k A) + loss q.1 C A)

def haze (T : Plan) (ℓ : Layout H) (A₀ : Fin m → Point → Prop) (A : Weighted (Site L)) :=
  A.eval (fun s => fog ℓ T.j T.n A₀ (coords s))

omit [NeZero L] in
theorem diff_small (hA : sparse A η) (hB : sparse B η) (u : Occ (Site L) p) (C : ℕ) (i : Fin p) :
    |diff u C A B i| ≤ η := by
  have h₁ := test_bounds u C A i
  have h₂ := test_bounds u C B i
  have hv := h₁.2.trans (hA (place u i))
  have hw := h₂.2.trans (hB (place u i))
  rw [diff,abs_le]
  constructor <;> linarith only [h₁.1,h₂.1,hv,hw]

theorem diff_limited (hA : sparse A T.η) (hB : sparse B T.η) (hη : 0 ≤ T.η)
    (u : Occ (Site L) p) (C : ℕ) (ℓ : Layout H) :
    limited u (diff u C A B) (T.rad ℓ) (T.localFee ℓ C) := by
  intro v
  refine (diff_sum u C A B (fun i => flag (Near (T.rad ℓ) (coords (place u i)) v))
    (fun _ => flag_nonneg _)).trans ?_
  rw [Plan.localFee,two_mul]
  exact add_le_add (adjacent hA hη u C _ _) (adjacent hB hη u C _ _)

theorem diff_weather (u : Occ (Site L) p) (C k : ℕ) (A B : Weighted (Site L))
    (T : Plan) (ℓ : Layout H) (A₀ : Fin m → Point → Prop) :
    weather ℓ T.j T.n A₀ u k (diff u C A B) ≤
      C * A.eval (bill ℓ T.j T.n A₀ u k) + C * B.eval (bill ℓ T.j T.n A₀ u k) := by
  have hn (x : Site L) : 0 ≤ bill ℓ T.j T.n A₀ u k x :=
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (flag_nonneg _))
  exact (diff_sum u C A B _ (fun i => hn (place u i))).trans
    (add_le_add (localized u C A _ hn) (localized u C B _ hn))

end Mott.Profile
