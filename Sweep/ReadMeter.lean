module

public import Sweep.ReadExtend

/-! # An extension bounded on arbitrary bags that is exact under the slot count bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}

variable [Fintype τ] [DecidableEq τ] {m₀ j : ℕ} {r : ℝ} {b : LocalTerm} {i : Axis}
  {a : Disk R} {z : Survey R K n m} {v w : ℝ}

open Sweep.Chain
variable {Q : ℕ} {f : Survey R K n m → ℝ}


def scaled (b v : ℝ) := if |v| ≤ b then (v+b)/(2*b) else 0

theorem scaled_unit (b v : ℝ) : scaled b v ∈ Set.Icc (0:ℝ) 1 := by
  unfold scaled
  split
  · rename_i h
    rcases (abs_nonneg _).trans h |>.eq_or_lt with he|he
    · simp [← he]
    have := abs_le.mp h
    exact ⟨div_nonneg (by linarith) (by positivity),(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem scaled_eq (h : |v| ≤ w) : 2*w*scaled w v - w = v := by
  rw [scaled,ite_eq_left h]
  by_cases hw : w = 0
  · rw [hw] at h ⊢
    simp [abs_nonpos_iff.mp h]
  field_simp
  ring

def meter (τ : Type) [Fintype τ] [DecidableEq τ] (d Q m₀ k j : ℕ)
    (r : ℝ) (b : LocalTerm) (i : Axis) (a : Disk R) (z : Survey R K n m) :=
  scaled (fieldCap Q k) (readField τ d m₀ k j r b i a z)

def observe (hl : width R ≤ L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (f : Survey R K n m → ℝ) (u : Site L) (z : FilmBag L K n m × Noise L K n m) :=
  f (survey (pointAt hl u) hk cal z.1 z.2)

variable [NeZero L] [NeZero p]

theorem meter_field (hr : k+m₀+1+j+5 ≤ R) (B : Book τ L K n m p d)
    (hl : width R ≤ L) (hs : Crowded B.floorSite Q) (hp : 0 < r) (hu : r ≤ 1/2)
    (b : LocalTerm) (i : Axis) (a : Disk R) (ξ : Noise L K n m) (u : Site L) :
    2 * fieldCap Q k * observe hl B.two B.cal (meter τ d Q m₀ k j r b i a) u (B.bag,ξ) -
      fieldCap Q k = B.rollField m₀ k j r b i (pointAt hl 0 a) ξ u := by
  change 2 * _ * scaled _ (readField τ d m₀ k j r b i a (B.recordAt hl u ξ)) - _ = _
  rw [read_correct hr]
  exact scaled_eq (b.size (B.floor_built _) (B.floor_embedded (B.roll_follows ξ)) hs hp hu _ _ _ _ _ _ _)

end Mott.Spatial
