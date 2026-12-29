module

public import Sweep.WeekEdge

/-! # Each recorded exchange is contained strictly after its strip cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

def group (i : B.Mark) := i.val.1.1

def Framed (B : Book (Fin (k+1) × τ) L K n m p d) (_h : Weeks k l₀ m) :=
  ∀ i, (B.group i).val*(l₀+1) < (B.path i).a.1.val ∧
    (B.path i).b.1.val < ((B.group i).val+1)*(l₀+1)

theorem framed {D : Calendar τ l₀ d} (hc : B.cal = h.book D) : B.Framed h := by
  intro i
  have ha : (B.path i).a.1 = h.time (B.group i) (D.layer i.val.1.2) := by
    change B.cal.layer i.val.1 = _
    exact congrArg (fun U : Calendar (Fin (k+1) × τ) m d => U.layer i.val.1) hc
  have hb : (B.path i).b.1.val ≤ (B.path i).a.1.val + d :=
    bell_within _ (B.cal.room i.val.1) _
  have ht : 0 < (D.layer i.val.1.2).val :=
    Nat.pos_of_ne_zero (fun he => D.start _ (Fin.ext he))
  rw [ha] at hb ⊢
  exact ⟨by rw [Weeks.val]; omega,hb.trans_lt (h.room_left D _ _)⟩

def BlockSite (b : Fin (k+1)) (x : Site L) :=
  ∀ l, h.slot b l → (l,x) ∈ support B.z → ∃ i, B.Covers i l x

def localAddr (π : Reel p n m) (b : Fin (k+1)) (a : Fin p) :=
  B.chart.site (markPort π (h.cut b) a)

def localName [NeZero p] (π : Reel p n m) (b : Fin (k+1)) (x : Site L) :=
  (offsetPerm π (h.cut b)).symm (B.seat (h.cut b) x)

theorem local_zero (π : Reel p n m) (a : Fin p) :
    B.localAddr h π 0 a = B.address a := by rw [localAddr,h.zero,mark_zero]; rfl

variable (hc : B.Framed h)
include hc

theorem frame_bounds (i : B.Mark) (hi : B.Covers i l x) :
    (B.group i).val*(l₀+1) < l.val ∧ l.val < ((B.group i).val+1)*(l₀+1) :=
  ⟨(hc i).1.trans_le hi.1,lt_of_le_of_lt hi.2.1 (hc i).2⟩

theorem start_slot (i : B.Mark) : h.slot (B.group i) (B.path i).a.1 :=
  ⟨(hc i).1.le,(B.frame_bounds h hc i (B.covers_at i (.inl rfl))).2⟩

theorem no_cover (b : Fin (k+1)) (i : B.Mark) : ¬B.Covers i (h.time b 0) x := by
  intro hi
  obtain ⟨h₁,h₂⟩ := B.frame_bounds h hc i hi
  have he := h.single (h.at_time b 0) (show h.slot (B.group i) (h.time b 0) from ⟨h₁.le,h₂⟩)
  rw [he,h.val,Fin.val_zero] at h₁
  omega

theorem free_cut (b : Fin (k+1)) (x : Site L) : B.Free (h.cut b) x :=
  fun i he hi => B.no_cover h hc b i (B.covers_of_serial i hi.1.le hi.2 he)

theorem cut_count (hx : B.BlockSite h b x) : input (atTime B.z (h.cut b)) x = 1 := by
  have hh : (h.time b 0,x) ∉ support B.z := by
    intro hu
    obtain ⟨i,hi⟩ := hx _ (h.at_time b 0) hu
    exact B.no_cover h hc b i hi
  rw [input,atTime,Weeks.cut,vacant_row hh]; rfl

end Book
end Mott
