module

public import Sweep.DealSlots
public import Sweep.BaseField

/-! # Incoming labels ordered by displacement and source rank only -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent


abbrev SlotKey := (Axis → ℝ) × ℕ

def slotKey (s : Port p n m) : SlotKey := (fun i => disp B i s,B.rank s)

theorem same_start {a b z : Site L} (h : ∀ i, jumpR i a z = jumpR i b z) : a = b := by
  funext i
  apply Fin.ext
  have ha : ((a i).val:ℝ) < L := by exact_mod_cast (a i).isLt
  have hb : ((b i).val:ℝ) < L := by exact_mod_cast (b i).isLt
  have ht := h i
  suffices ((a i).val:ℝ) = (b i).val by exact_mod_cast this
  unfold jumpR seam at ht
  split_ifs at ht <;> linarith only [ht,ha,hb,Nat.cast_nonneg (α := ℝ) (a i).val,
    Nat.cast_nonneg (α := ℝ) (b i).val]

theorem slotKey_inj (t : Stamp n m) (x : Site L) :
    Function.Injective (fun i : B.Incoming t x => B.slotKey (t,i.val)) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hs : B.chart.site (t,i.val) = B.chart.site (t,j.val) := by
    apply same_start (z := x)
    intro a
    simpa only [slotKey,disp_jump,i.property,j.property] using congrFun h₁ a
  exact Subtype.ext (congrArg Prod.snd (B.rank_unique (s := (t,i.val)) (v := (t,j.val)) rfl hs h₂))

def keys (t : Stamp n m) (x : Site L) : Finset SlotKey :=
  univ.image fun i : B.Incoming t x => B.slotKey (t,i.val)

theorem mem_keys {b : SlotKey} : b ∈ B.keys t x ↔
    ∃ i : Fin p, B.chart.dest (t,i) = x ∧ B.slotKey (t,i) = b := by
  simp [keys,Incoming]

theorem keys_card (t : Stamp n m) (x : Site L) : #(B.keys t x) = (B.degree t x).val := by
  rw [keys,card_image_of_injective _ (B.slotKey_inj t x),card_univ,B.incoming_count]

def keyLabel (t : Stamp n m) (x : Site L) : B.Incoming t x ≃ B.keys t x :=
  Equiv.ofBijective (fun i => ⟨B.slotKey (t,i.val),B.mem_keys.mpr ⟨_,i.property,rfl⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
      B.slotKey_inj t x (congrArg Subtype.val h),by rw [Fintype.card_coe,B.keys_card,B.incoming_count]⟩)

def inIndex (t : Stamp n m) (x : Site L) :
    B.Incoming t x ≃ Fin (B.degree t x).val :=
  (B.keyLabel t x).trans (Finset.equivFinOfCardEq (B.keys_card t x))

end Mott.Book
