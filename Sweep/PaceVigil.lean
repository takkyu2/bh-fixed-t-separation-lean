module

public import Sweep.VigilDrive
public import Sweep.LaneStart
public import Sweep.WireFilm

/-! # Bounding the displacement of every aligned trajectory in a fixed band -/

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

variable [NeZero p] (hc : B.Framed h)


variable {U : ℕ} (ha : B.Aligned π) (c : Toss B.Mark)

def boundedBands (U : ℕ) :=
  1 ≤ U ∧ ∀ b x, ∃ Q, B.Vigil h b Q ∧ Q x ∧ ∀ y, Q y → separation x y ≤ U

variable (hu : B.boundedBands h U)

theorem edge_dist (h : y ∈ (cubicGraph L).hood x) : separation x y ≤ 1 := by
  simpa only [sep_self,zero_add] using (cubic_sep x h).2

include hc ha

theorem strip_stay (hl : h.slot b t.1) (hx : B.BlockSite h b x) :
    separation x (B.chart.site (markPort π t (B.localName h π b x))) ≤ 1 := by
  have ht := B.holds h hc ha hx hl
  by_cases hf : B.Free t x
  · rw [ht.1 hf,sep_self]; omega
  unfold Free at hf
  push Not at hf
  obtain ⟨i,hi,hb⟩ := hf
  have hh := ht.2 i hi hb
  have hv : B.Input i (markPort π (B.path i).a (B.localName h π b x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hh]; exact hi⟩
  have he := B.between ha.follows hv hb
  rw [carry_mark] at he
  rw [he]
  rcases hi with rfl|rfl
  · exact edge_dist (cubicGraph_edge i.val.2.1)
  rw [sep_self]; omega

include hu

theorem strip_pace (hl : h.slot b t.1) (a : Fin p) :
    separation (B.localAddr h π b a) (B.chart.site (markPort π t a)) ≤ U := by
  by_cases hx : B.BlockSite h b (B.localAddr h π b a)
  · have he := B.strip_stay h hc ha hl hx
    rw [← B.addr_local h hc hx] at he
    exact he.trans hu.1
  obtain ⟨Q,hq,hh,ht⟩ := hu.2 b (B.localAddr h π b a)
  exact ht _ ((B.vigil_port h hc ha hq hx hl).mpr hh)

theorem strip_seam (b : Fin (k+1)) (a : Fin p) :
    separation (B.localAddr h π b a)
      (B.localAddr h π (finRotate _ b) (Lane.move (turn π) b a)) ≤ U := by
  obtain ⟨Q,hq,hh,ht⟩ := hu.2 b (B.localAddr h π b a)
  exact ht _ ((B.vigil_seam h hc ha hq a).mpr hh)

theorem strip_cut (b : Fin (k+1)) (a : Fin p) :
    separation (B.chart.site (sectionAt (0,0) a)) (B.localAddr h π b a) ≤ b.val * U := by
  induction b using Fin.induction with
  | zero => simp [localAddr,sep_self]
  | succ b ih =>
    have he := B.strip_seam h hc ha hu b.castSucc a
    rw [rotate_mid,Lane.move,ite_eq_right (Fin.castSucc_ne_last _)] at he
    rw [Fin.val_succ,Nat.succ_mul]
    exact (sep_triangle _ (B.localAddr h π b.castSucc a) _).trans (Nat.add_le_add ih he)

theorem aligned_pace (t : Stamp n m) (a : Fin p) :
    separation (B.chart.site (sectionAt (0,0) a)) (B.chart.site (markPort π t a)) ≤ (k+1)*U := by
  obtain ⟨⟨b,i⟩,hi⟩ := (finProdFinEquiv.trans (finCongr h.size.symm)).surjective t.1
  have hl : h.slot b t.1 := (show h.time b i = t.1 from hi) ▸ h.at_time b i
  refine (sep_triangle _ (B.localAddr h π b a) _).trans
    ((Nat.add_le_add (B.strip_cut h hc ha hu b a) (B.strip_pace h hc ha hu hl a)).trans ?_)
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ b.isLt

end Book
end Mott
