module

public import Sweep.GeoFrame
public import Sweep.GeoLedger

/-! # Local costs on a walk, with chord discounts and midpoint factors -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


variable {S : Type} [DecidableEq S]

def sees (A : S → Finset S) (u : S) (p : List S) (k : ℕ) : Prop :=
  ∃ y, p[k-1]? = some y ∧ y ∈ A u

def mids (A : S → Finset S) (x : S) (p : List S) (k : ℕ) :=
  (A x).filter (fun u => sees A u p k ∧ u ∉ p.take k)

def gate (A : S → Finset S) (x : S) (p : List S) (k c : ℕ) : ℝ :=
  if sees A x p k then (c : ℝ) / unit else 1

def pay (A : S → Finset S) (x : S) (p : List S) : ℝ :=
  2/9 * (97531 / (unit : ℝ))^(mids A x p 2).card *
    (96800 / (unit : ℝ))^(mids A x p 4).card *
    (96800 / (unit : ℝ))^(mids A x p 6).card *
    (96800 / (unit : ℝ))^(mids A x p 8).card *
    gate A x p 3 81766 * gate A x p 5 87262 * gate A x p 7 93126

omit [DecidableEq S] in
theorem gate_pos (A : S → Finset S) (x : S) (p : List S) (k c : ℕ) (hc : 0 < c) :
    0 < gate A x p k c := by
  unfold gate unit
  split <;> positivity

theorem pay_pos (A : S → Finset S) (x : S) (p : List S) : 0 < pay A x p := by
  have h₁ := gate_pos A x p 3 81766 (by decide)
  have h₂ := gate_pos A x p 5 87262 (by decide)
  have h₃ := gate_pos A x p 7 93126 (by decide)
  have hu : 0 < unit := by decide
  unfold pay
  positivity

variable [AddCommGroup S] {A : S → Finset S} (F : Frame A) (x : S)
  {us : List Lift} (hs : ∀ u ∈ us, Small 8 u)

def realize (F : Frame A) (x : S) (u : Lift) := x + F.emb u

include hs in
omit [DecidableEq S] in
theorem local_mem {u : Lift} (hu : Small 9 u) :
    label u ∈ us.map label ↔ realize F x u ∈ us.map (realize F x) := by
  simp only [List.mem_map,realize]
  exact exists_congr fun v => and_congr_right fun hv =>
    F.local_eq x ((hs _ hv).mono (by decide)) hu

include hs in
omit [DecidableEq S] in
theorem local_see {u : Lift} (hu : Small 8 u) (k : ℕ) :
    sees A (realize F x u) (us.map (realize F x)) k ↔
      ∃ y, (us.map label)[k-1]? = some y ∧ nextTo (label u) y = true := by
  unfold sees
  rw [List.getElem?_map,List.getElem?_map]
  cases he : us[k-1]? with
  | none => simp
  | some v =>
    have hv := hs v (List.mem_of_getElem? he)
    simp [F.local_adj x hu hv,realize]

include hs in
omit [DecidableEq S] in
theorem chord_cast (k c : ℕ) :
    (chord (us.map label) k c : ℝ) / unit =
      gate A x (us.map (realize F x)) k c := by
  have he := local_see F x hs (small_zero.mono (by decide)) k
  rw [label_zero,show realize F x 0 = x by simp [realize]] at he
  unfold gate chord
  simp only [he]
  cases (us.map label)[k-1]? with
  | none => norm_num [unit]
  | some u =>
    by_cases h : nextTo base u = true <;> simp [h,unit]

include hs in
omit [DecidableEq S] in
theorem common_ok (k : ℕ) (d : Dir) :
    common (us.map label) k d = true ↔
      sees A (F.atDir x d) (us.map (realize F x)) k ∧
      F.atDir x d ∉ (us.map (realize F x)).take k := by
  have hm := local_mem F x (us := us.take k) (fun v hv =>
    hs _ (List.mem_of_mem_take hv)) ((small_vec d).mono (by decide))
  have he := local_see F x hs ((small_vec d).mono (by decide)) k
  have hl : label (vec d) = move base d := by
    simpa [label_zero] using label_add (small_zero.mono (by decide)) d
  rw [hl] at hm he
  change _ ↔ sees A (realize F x (vec d)) _ _ ∧ realize F x (vec d) ∉ _
  rw [he,← List.map_take,← hm]
  unfold common
  rw [← List.map_take]
  cases (us.map label)[k-1]? <;> simp

include hs in
theorem count_eq (k : ℕ) :
    nearCount (us.map label) k = (mids A x (us.map (realize F x)) k).card := by
  rw [nearCount,← sum_six,mids,← F.range x,card_filter,sum_image (F.injective x).injOn]
  refine sum_congr rfl fun d _ => ?_
  simp only [← common_ok F x hs]
  cases common (us.map label) k d <;> simp

include hs in
theorem middle_cast (k c : ℕ) :
    (middle (us.map label) k c : ℝ) / (unit:ℝ)^6 =
      ((c:ℝ) / unit)^(mids A x (us.map (realize F x)) k).card := by
  have h : nearCount (us.map label) k ≤ 6 := by
    rw [count_eq F x hs]
    refine (card_filter_le _ _).trans ?_
    rw [← F.range x]
    exact card_image_le.trans (by simp [Dir])
  let m := nearCount (us.map label) k
  rw [middle,← count_eq F x hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,div_pow]
  have hu : (0:ℝ) < unit := by norm_num [unit]
  field_simp
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]

end Sweep.Geo
