module

public import Sweep.PinContrast

/-! # The normalized field on the network with absorption at every pin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def chance (B : Finset α) (P : Finset α) :=
  (fair ι).law.event fun c => mesh (D.run c) P = B

def field (B : Finset α) (P : Finset α) (q : α → ℝ) (z : α) :=
  ((fair ι).law.eval fun c => entry (D.run c) B P q z) / chance D B P

def outgoing (B : Finset α) (P : Finset α) (q : α → ℝ) (z : α) :=
  ((fair ι).law.eval fun c => out (D.run c) B P q z) / chance D B P

theorem chance_pos (hc : mesh (D.run c) P = B) : 0 < chance D B P := by
  rw [chance,Weighted.event_flag]
  exact (fair ι).eval_pos (fun _ => flag_nonneg _) (x := c) (by rw [flag_one hc]; norm_num)

theorem cut_eval (B P : Finset α) (q : α → ℝ) (z : α) :
    ((fair ι).law.eval fun a => cut P (entry (D.run a) B P q) z) / chance D B P =
      cut P (field D B P q) z := by
  by_cases h : z ∈ P
  · simp [cut,h,Weighted.eval_const]
  simp [cut,h,field]

theorem outgoing_eq (hc : mesh (D.run c) P = B) (q : α → ℝ)
    (hz : z ∈ B) : outgoing D B P q z = cut P (field D B P q) z + q z := by
  have hp := chance_pos D hc
  rw [← cut_eval D B P q z,outgoing]
  simp only [step hz,Weighted.eval_add,Weighted.eval_mul]
  rw [add_div]
  exact congrArg (_ + ·) (mul_div_cancel_right₀ _ hp.ne')

theorem switch_mean (hg : D.Gate i x y)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (P : Finset α) (q : α → ℝ) :
    field D B P q x = (outgoing D B P q (D.left i) + outgoing D B P q (D.right i)) / 2 ∧
    field D B P q y = (outgoing D B P q (D.left i) + outgoing D B P q (D.right i)) / 2 := by
  let l := fun c => out (D.run c) B P q (D.left i)
  let r := fun c => out (D.run c) B P q (D.right i)
  have hi : Ignores {i} (fun c => l c - r c) := by
    intro a b h
    by_cases hn : a i = b i
    · rw [h.eq_of_at hn]
    exact contrast (D.toggle i a b h hn) hl hr P q
  have ht := (fair ι).independent hi true
  change _ = 1/2 * _ at ht
  rw [Weighted.eval_sub] at ht
  have he (c) (z) : out (D.run c) B P q z = entry (D.run c) B P q (D.run c z) := by simp [entry]
  have hx (c) : entry (D.run c) B P q x =
      l c - flag (c i = true) * (l c - r c) := by
    simp only [l,r,he,hg.left,hg.right,flag]
    split <;> ring
  have hy (c) : entry (D.run c) B P q y =
      r c + flag (c i = true) * (l c - r c) := by
    simp only [l,r,he,hg.left,hg.right,flag]
    split <;> ring
  constructor
  · unfold field outgoing
    simp only [hx]
    rw [Weighted.eval_sub,ht]
    unfold l r
    ring
  unfold field outgoing
  simp only [hy]
  rw [Weighted.eval_add,ht]
  unfold l r
  ring

theorem switch_law (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hl : D.left i ∈ B) (hr : D.right i ∈ B) (q : α → ℝ) :
    let w := (cut P (field D B P q) (D.left i) + q (D.left i) +
      (cut P (field D B P q) (D.right i) + q (D.right i))) / 2
    field D B P q (D.run c (D.left i)) = w ∧ field D B P q (D.run c (D.right i)) = w := by
  obtain ⟨x,y,hg⟩ := hb.pair i
  have ht := switch_mean D hg hl hr P q
  rw [outgoing_eq D hc q hl,outgoing_eq D hc q hr] at ht
  dsimp only
  rw [hg.left,hg.right]
  split
  · exact ht.symm
  exact ht

theorem unbranched (hc : mesh (D.run c) P = B) (q : α → ℝ)
    (hz : z ∈ B) (hd : ∀ a, D.run a z ∈ B → D.run a z = D.run c z) :
    field D B P q (D.run c z) = cut P (field D B P q) z + q z := by
  rw [← outgoing_eq D hc q hz]
  refine congrArg (· / chance D B P) ((fair ι).law.eval_congr fun a _ => ?_)
  rw [show out (D.run a) B P q z = entry (D.run a) B P q (D.run a z) by simp [entry]]
  by_cases ha : D.run a z ∈ B
  · rw [hd a ha]
  simp only [entry,out_closed hz ha]

theorem single_law (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (hz : z ∈ B)
    (ht : ∀ i, z = D.left i ∨ z = D.right i → ¬(D.left i ∈ B ∧ D.right i ∈ B)) :
    field D B P q (D.run c z) = cut P (field D B P q) z + q z := by
  refine unbranched D hc q hz fun a ha => ?_
  by_cases hv : ∃ i, z = D.left i ∨ z = D.right i
  · obtain ⟨i,h⟩ := hv
    obtain ⟨x,y,hg⟩ := hb.pair i
    have hn := ht i h
    rcases h with rfl|rfl
    · have hy : D.run c (D.right i) ∉ B :=
        fun h => hn ⟨hz,(closed hc _).mp h⟩
      rw [hg.left] at ha
      rw [hg.right] at hy
      rw [hg.left,hg.left]
      split_ifs at * <;> first | rfl | contradiction
    have hx : D.run c (D.left i) ∉ B :=
      fun h => hn ⟨(closed hc _).mp h,hz⟩
    rw [hg.right] at ha
    rw [hg.left] at hx
    rw [hg.right,hg.right]
    split_ifs at * <;> first | rfl | contradiction
  exact hb.other z (fun i h => hv ⟨i,.inl h⟩) (fun i h => hv ⟨i,.inr h⟩) a c

end Mott.Wind.Resolvent
