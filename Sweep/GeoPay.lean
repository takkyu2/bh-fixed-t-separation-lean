module

public import Sweep.GeoLocal

/-! # The physical local product agrees with the integer debit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


variable {S : Type} [DecidableEq S] {A : S → Finset S}

omit [DecidableEq S] in
theorem sees_take (A : S → Finset S) (x : S) (p : List S) {k : ℕ} (hk : k ≤ 8) :
    sees A x (p.take 8) k ↔ sees A x p k := by
  unfold sees
  rw [List.getElem?_take_of_lt (by omega : k - 1 < 8)]

omit [DecidableEq S] in
theorem gate_take (A : S → Finset S) (x : S) (p : List S) {k c : ℕ} (hk : k ≤ 8) :
    gate A x (p.take 8) k c = gate A x p k c := by
  simp only [gate,sees_take _ _ _ hk]

theorem mids_take (A : S → Finset S) (x : S) (p : List S) {k : ℕ} (hk : k ≤ 8) :
    mids A x (p.take 8) k = mids A x p k := by
  simp only [mids,sees_take _ _ _ hk,List.take_take,min_eq_left hk]

theorem pay_take (A : S → Finset S) (x : S) (p : List S) :
    pay A x (p.take 8) = pay A x p := by
  rw [pay,pay,mids_take _ _ _ (by decide),mids_take _ _ _ (by decide),
    mids_take _ _ _ (by decide),mids_take _ _ _ (by decide),gate_take _ _ _ (by decide),
    gate_take _ _ _ (by decide),gate_take _ _ _ (by decide)]

variable [AddCommGroup S] (F : Frame A) (x : S)

theorem transfer {us : List Lift} (hs : ∀ u ∈ us, Small 8 u)
    (he : x ∉ us.map (realize F x)) :
    (↑(numerator (us.map label)) : ℝ) / denominator = pay A x (us.map (realize F x)) := by
  have hm := local_mem F x hs (small_zero.mono (by decide))
  rw [label_zero,show realize F x 0 = x by simp [realize]] at hm
  have hh : (us.map label).contains base = false := by simpa using mt hm.mp he
  unfold numerator denominator
  rw [hh,ite_eq_right (by decide : ¬false = true),pay]
  have m := middle_cast F x hs
  have c := chord_cast F x hs
  have m₂ := m 2 97531
  have m₄ := m 4 96800
  have m₆ := m 6 96800
  have m₈ := m 8 96800
  push_cast at m₂ m₄ m₆ m₈
  rw [← m₂,← m₄,← m₆,← m₈,
    ← c 3 81766,← c 5 87262,← c 7 93126]
  push_cast
  have hu : (unit:ℝ) ≠ 0 := by norm_num [unit]
  field_simp

theorem score_eq {d : Dir} {w : List Dir} (hw : w.length ≤ 7)
    (he : F.prior x d ∉ x :: trail F x w) :
    score w d = pay A (F.prior x d) (x :: trail F x w) := by
  let y := F.prior x d
  let us := trace 0 (d :: w)
  have hs : ∀ u ∈ us, Small 8 u :=
    fun u h => (trace_small small_zero h).mono (by simp; omega)
  have heq : x :: trail F x w = us.map (realize F y) := by
    have h := trail_map F y 0 (d :: w)
    rw [map_zero,add_zero,trail,show F.atDir y d = x by
      simp [y,Frame.atDir,Frame.prior]] at h
    exact h
  change y ∉ x :: trail F x w at he
  rw [heq] at he
  have hl : scan base (d :: w) = us.map label := by
    rw [← label_zero,scan_map small_zero (by simp; omega)]
  rw [score,price,hl,heq]
  exact transfer F y hs he

end Sweep.Geo
