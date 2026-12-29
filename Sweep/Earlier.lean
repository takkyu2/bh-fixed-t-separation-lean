module

public import Sweep.OpenView

/-! # Upstream trajectories before the strip boundary -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
variable {T : ℕ} [DecidableEq ι] {D : Switches ι (Port p N M)}
  {f : Site T → Fin p} {x : Stamp N M → Chime T} {P : Picker ι (Stamp N M)}
  {c : Toss ι} {t : Stamp N M} {u : Site T}

variable {W : ℕ} {i : Fin (M+1)}


theorem rewind_before {n : ℕ} (h : n+1 ≤ serial t) : rewind t (n+1) ≠ terminal N M := by
  intro e
  have he := tick_rewind t n
  rw [e] at he
  have hh := rewind_mod t n
  rw [← he] at hh
  have ht : serial t < (M+1)*(N+1) := (finProdFinEquiv t).isLt
  simp only [terminal, tick_edge, finRotate_last, serial_zero, zero_add,
    Nat.mod_eq_of_lt (show n < (M+1)*(N+1) by omega)] at hh
  omega

theorem cut_count {C : ℕ} (h : C ≤ i.val) : C*(N+1) ≤ serial (cut N i) := by
  rw [serial_val,cut,Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)

theorem OpenView.retrace (H : OpenView D f x P)
    (hclock : n ≤ serial t) (hs : Slow (priorList x t n) k) (hu : Interior u (k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (t,f u)) (hq : ∀ l < n, D.Leads (q (l+1)) (q l)) :
    ∃ v l, q n = (rewind t n,f v) ∧ Travels (priorList x t n) u v l := by
  induction n with
  | zero => exact ⟨u,0,by simpa,by simp [priorList]; exact .nil _⟩
  | succ n ih =>
    have hs' := hs.short (prior_prefix x t (Nat.le_succ _)).isInfix
    obtain ⟨v,l,hv,hl⟩ := ih (by omega) hs' (fun _ h => hq _ (by omega))
    obtain ⟨y,hy⟩ := hq n (Nat.lt_succ_self _)
    obtain ⟨a,ha⟩ := P.exists_bit (rewind t (n+1)) y
    let z := x (rewind t (n+1))
    let w := act z a v
    have hn := hl.distance.trans (hs' _ _ _ hl)
    have hw : Interior w 2 := hu.shift (by
      have ht := sep_triangle u v w
      have hh : separation v w ≤ 1 := (moved _ _ _).trans (by unfold toll; split <;> omega)
      omega)
    refine ⟨w,l+(toll z v+0),?_,?_⟩
    · apply (D.run y).injective
      rw [hy,hv,H.rule _ _ hw y _ ha (rewind_before hclock),tick_rewind]
      simp only [w,z,act_self]
    rw [prior_append]
    exact hl.join (show Travels (priorList x (rewind t n) 1) v w (toll z v+0) by
      simp only [priorList,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,← rewind_add]
      exact .step a (.nil _))

theorem OpenView.location (H : OpenView D f x P)
    (hclock : n ≤ serial t) (hs : Slow (priorList x t n) k) (hu : Interior u (k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (t,f u)) (hq : ∀ l < n, D.Leads (q (l+1)) (q l)) :
    ∃ v, q n = (rewind t n,f v) ∧ separation u v ≤ k := by
  obtain ⟨v,l,hv,hl⟩ := H.retrace hclock hs hu q hz hq
  exact ⟨v,hv,hl.distance.trans (hs _ _ _ hl)⟩

theorem OpenView.locate (H : OpenView D f x P)
    (hi : W ≤ i.val) (hs : ∀ i, Slow (forwardList x i) k) (hu : Interior u (W*k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (cut _ i,f u)) (hq : ∀ l, D.Leads (q (l+1)) (q l))
    (hn : n ≤ W*(N+1)) :
    ∃ v, q n = (rewind (cut _ i) n,f v) ∧ separation u v ≤ W*k :=
  H.location (hn.trans (cut_count hi)) (prior_slow hs i hn) hu q hz (fun l _ => hq l)

theorem OpenView.back_at (H : OpenView D f x P) {y : Toss (Fin n)}
    (hclock : n ≤ serial t) (hr : ∀ j : Fin n, P.Reads (rewind t (j.val+1)) c (y j))
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+2))
    {l : ℕ} (hl : l ≤ n) :
    back (D.run c) (t,f u) l = (rewind t l,
      f (ride ((realized (backwards x t n) y).take l) u)) := by
  let w := realized (backwards x t n) y
  have hw : Slow (w.map Prod.fst) k := by rw [realized_marks]; exact hs
  change _ = (rewind t l,f (ride (w.take l) u))
  induction l with
  | zero => simp [ride]
  | succ l ih =>
    have hlen : l < w.length := by simpa [w,realized] using hl
    have hy : Interior (ride (w.take (l+1)) u) 2 :=
      hu.shift (Nat.add_le_add_right (hw.prefix _ _) _)
    have hstep := H.rule (rewind t (l+1)) _ hy c _ (hr ⟨l,hl⟩) (rewind_before (hl.trans hclock))
    have he : w[l] = (x (rewind t (l+1)),y ⟨l,hl⟩) := by
      exact List.getElem_ofFn (f := fun j => (backwards x t n j,y j)) hlen
    rw [List.take_succ_eq_append_getElem hlen,he,ride_append,Perm.mul_apply] at hstep ⊢
    apply (D.run c).injective
    rw [apply_back,ih (by omega),hstep,tick_rewind]
    simp [ride,ringAct,act_self]

variable [Fintype ι]

theorem OpenView.first_pass (H : OpenView D f x P) (A : Fin p → Prop)
    (hclock : n ≤ serial t) (ht : n ≤ (M+1)*(N+1)) {C : ℕ} (hc : n ≤ C*(N+1))
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+2))
    {W : Site T → Prop} (hw : ∀ v, W v → A (f v)) :
    (fair ι).law.event (fun c => ¬Arrives (D.run c) (t,f u) A C) ≤
      (fair _).law.event (fun y => NoHit N W (realized (backwards x t n) y) u) := by
  let good := fun y => ¬NoHit N W (realized (backwards x t n) y) u
  refine (Weighted.event_mono _ ?_).trans ((P.risk (previous t ht) good).trans ?_)
  · intro c _ hn he
    obtain ⟨y,hy,hg⟩ := he
    apply hg
    intro l hl he
    have hl' : l ≤ n := by simpa [realized] using hl
    obtain ⟨m,rfl⟩ := he
    rw [Nat.mul_comm] at hl' ⊢
    intro h
    refine hn ⟨m,Nat.le_of_mul_le_mul_right (hl'.trans hc) (Nat.succ_pos _),?_⟩
    rw [H.back_at (y := y) hclock hy hs hu hl']
    exact hw _ h
  exact Weighted.event_mono _ fun _ _ h => Classical.byContradiction h

theorem OpenView.enters [NeZero T] (H : OpenView D f x P) (A : Fin p → Prop)
    {θ : ℝ} {C d d' : ℕ} {i : Fin (M+1)} (U : Plan N M R b k₀ j)
    (hi : C ≤ i.val) (hs : Screen R b k₀ j k a θ x)
    (hc : horizon k₀ j*b ≤ C*(N+1))
    (hu : Interior u (C * (256*R)+2)) (o : Sign)
    (hw : ∀ v, Inward u o d d' v → A (f v))
    (hk : 0 < k₀) (hd : 2*d ≤ k₀) (hd' : 2^25*budget k₀ j ≤ d')
    (hl : d' < T) (ht : N+1 ∣ k₀*b) :
    (fair ι).law.event (fun c => ¬Arrives (D.run c) (cut N i,f u) A C) ≤ (63/64:ℝ)^j := by
  refine (H.first_pass A (hc.trans (cut_count hi)) U.fits hc (prior_slow hs.pace i hc) hu hw).trans ?_
  exact (noHit_realized _ _ _ ht).trans ((hs.compass i).enter hk hd hd' hl u o)

open scoped Fin.NatCast
variable {P₀ : Finset (Port p N M)} {Y : Survey (Port p N M)} {z v : Port p N M}

theorem OpenView.fresh (H : OpenView D f x P)
    (hi : W ≤ i.val) (hs : ∀ i, Slow (forwardList x i) k) (hu : Interior u (W*k+3))
    (hw : W < M+1) (hz : z = (cut _ i,f u))
    (ha : ∀ v, separation u v ≤ W*k → ∀ t, (t,f v) ∈ Y.starts → t = cut _ i)
    (I : Current Y D P₀ c) : I.Fresh z (W*(N+1)) := by
  intro l hl hn hh
  obtain ⟨v,hv,he⟩ := H.locate hi hs hu (I.path z) hz (fun l => (I.edge z l).1) hn
  have ht := ha v he _ (hv ▸ hh)
  have hh' : l < (M+1)*(N+1) :=
    hn.trans_lt (Nat.mul_lt_mul_of_pos_right hw (by omega))
  exact hl.ne' (rewind_injective (cut N i) hh' (by positivity)
    (ht.trans (rewind_zero _).symm))

theorem Current.open_peak (I : Current Y D P₀ c) (hz : z ∈ Y.starts)
    (hi : 0 < I.inflow z) (hY : Y.row = N)
    (hf : I.Fresh z (W*(N+1)))
    (hg : ∀ w ∈ Y.starts, I.Fresh w (Y.length (D.run c) w))
    (hlate : m ≤ i.val) (H : OpenView D f x P) (hs : ∀ i, Slow (forwardList x i) k)
    (hu : Interior u (m*k+3)) (ht : back (D.run c) z (Y.length (D.run c) z) = (cut N i,f u))
    (hn : 0 < n) (hm : n ≤ m) (hw : Y.limit+m ≤ W) :
    ∃ v, separation u v ≤ m*k ∧
      Kept Y (D.run c) P₀ (cut N (i-(n:Fin (M+1))),f v) ∧
      I.inflow z ≤ I.outflow (cut N (i-(n:Fin (M+1))),f v) := by
  let a := Y.length (D.run c) z
  have he : a + n*(N+1) ≤ W*(N+1) := by
    unfold a; rw [Survey.length,hY,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add (Y.bound _ _) hm).trans hw)
  obtain ⟨hk,hv⟩ := I.high_kept hz hi (n := a+n*(N+1))
    (fun _ h₁ h₂ => hf _ h₁ (h₂.trans he)) hg (Nat.lt_add_of_pos_right (by positivity))
  let q := fun l => I.path z (a+l)
  have hq : q 0 = (cut N i,f u) := (I.through_line hz le_rfl).trans ht
  obtain ⟨v,hl,hd⟩ := H.locate hlate hs hu q hq
    (fun l => (I.edge z (a+l)).1) (Nat.mul_le_mul_right _ hm)
  change I.path z (a+n*(N+1)) = _ at hl
  rw [cut,rewind_cut] at hl
  rw [hl] at hk hv
  exact ⟨v,hd,hk,hv⟩

end Mott

