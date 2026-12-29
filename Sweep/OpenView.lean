module

public import Mott.LocalBound
public import Mott.Peak
public import Mott.Back

/-! # Local comparison in a strip closed by an arbitrary permutation -/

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

open scoped Fin.NatCast
variable {P₀ : Finset (Port p N M)} {Y : Survey (Port p N M)} {z v : Port p N M}

variable [Fintype ι] {I : Current Y D P₀ c}

variable {w : List (Ringing T)} {y : Toss (Fin (N+1))} {l : Fin (N+1)}

variable {B : ℕ} {d : ℝ} {q : Site T}


structure OpenView (D : Switches ι (Port p N M)) (f : Site T → Fin p)
    (x : Stamp N M → Chime T) (P : Picker ι (Stamp N M)) : Prop where
  inject : ∀ {u v}, Interior u 1 → Interior v 1 → f u = f v → u = v
  gate : ∀ t u, Interior u 2 → ∀ i, InputOf D i (t,f u) ↔
    Chime.meets (x t) u ∧ P.get t = some i
  hit : ∀ t u, Interior u 2 → Chime.meets (x t) u → ∃ i, P.get t = some i
  rule : ∀ t u, Interior u 2 → ∀ c b, P.Reads t c b → t ≠ terminal N M →
    D.run c (t,f u) = (tick N M t,f (Chime.act (x t) b u))

omit [Fintype ι] in
theorem OpenView.along (H : OpenView D f x P) (h : P.Fits (scanRow i) c y)
    (hs : Slow (forwardList x i) k) (hu : Interior u (k+2)) :
    Motion D c f i (filmWord x i y) u := by
  constructor
  intro l
  have hl : l.castSucc.val < (filmWord x i y).length := by
    simp [filmWord,realized]
  have hw : Slow ((filmWord x i y).map Prod.fst) k := by
    rw [filmWord,realized_marks]; exact hs
  have he := H.rule _ _ (hu.shift (Nat.add_le_add_right (hw.prefix l.val u) 2)) c _
    (h l.castSucc) (by change (i,l.castSucc) ≠ (Fin.last M,Fin.last N); simp)
  change D.run c ((i,l.castSucc),f (ride ((filmWord x i y).take l.val) u)) =
    (tick N M (i,l.castSucc),f (act (x (i,l.castSucc)) (y l.castSucc)
      (ride ((filmWord x i y).take l.val) u))) at he
  rw [tick_middle] at he
  rw [person,person,Fin.val_succ,← Fin.val_castSucc l,List.take_succ_eq_append_getElem hl,filmWord_at hl,ride_append]
  exact he

omit [Fintype ι] in
theorem OpenView.observe (H : OpenView D f x P) (hc : Clocked D) (h : P.Fits (scanRow i) c y)
    (hs : Slow (forwardList x i) B) :
    Observed D c f i (filmWord x i y) B := by
  let w := filmWord x i y
  have hw : Slow (w.map Prod.fst) B := by unfold w; rw [filmWord,realized_marks]; exact hs
  have he (l : Fin (N+1)) (u : Site T) (hu : Interior u (B+2)) :
      Interior (ride (w.take l.val) u) 2 := hu.shift (Nat.add_le_add_right (hw.prefix l.val u) 2)
  refine ⟨hc,hw,by simp [filmWord,realized],fun _ hu => H.along h hs hu,?_,?_⟩
  · intro l hl u hu
    rw [filmWord_at hl]
    constructor
    · intro hm
      obtain ⟨r,hr⟩ := H.hit (i,l) _ (he l u hu) hm
      exact ⟨r,(H.gate _ _ (he l u hu) _).mpr ⟨hm,hr⟩⟩
    rintro ⟨r,hr⟩; exact ((H.gate (i,l) _ (he l u hu) _).mp hr).1
  intro l u q hu hq a b ha hb
  exact Option.some.inj (((H.gate (i,l) _ (he l u hu) _).mp ha).2.symm.trans
    ((H.gate (i,l) _ (he l q hq) _).mp hb).2)

theorem OpenView.local_bound [NeZero T] (H : OpenView D f x P)
    (hc : Clocked D) (I : Current Y D P₀ c)
    (hp : OnCuts P₀) (hY : Y.row = N) (hy : OnCuts Y.starts)
    (hs : Slow (forwardList x i) B) (hw : Working x P (scanRow i) k a c)
    (hu : Interior u (9*B+2)) (hq : separation u q ≤ B)
    (hm : Kept Y (D.run c) P₀ (cut _ i,f u)) (hm' : Kept Y (D.run c) P₀ (cut _ i,f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k)
    (he : ∀ v, separation u v ≤ 8*B → (v ∈ A ↔ ¬Kept Y (D.run c) P₀ (cut _ i,f v)))
    (hn : 0 ≤ d)
    (ht : ∀ v, separation u v ≤ 8*B → Kept Y (D.run c) P₀ (cut _ i,f v) →
      I.debit (cut _ i,f v) ≤ d) :
    (I.outflow (cut _ i,f u) - I.outflow (cut _ i,f q))^2 ≤ travelCost B a * d := by
  obtain ⟨y,hf,hg⟩ := hw
  have ho := H.observe hc hf hs
  let W := fun v => separation u v ≤ 8*B ∧ Kept Y (D.run c) P₀ (cut N i,f v)
  let δ := Real.sqrt (2*d)
  have hd : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ : δ^2 = 2*d := Real.sq_sqrt (by positivity)
  have hh : Bound (filmWord x i y) W (fun v => I.outflow (cut _ i,f v)) ((2*B+1:ℝ)*δ) := by
    intro v z hv hz hc'
    have hv' := hv.1
    have hz' := hz.1
    refine ho.pair_change I hp hY hy (hu.shift (by omega)) (hu.shift (by omega))
      hv.2 hz.2 hd ?_ ?_ hc'
    · rw [hδ]; exact mul_le_mul_of_nonneg_left (ht v hv.1 hv.2) zero_le_two
    rw [hδ]; exact mul_le_mul_of_nonneg_left (ht z hz.1 hz.2) zero_le_two
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  have hv := hg.detour ho.pace (mul_nonneg (by positivity) hd) hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq
  have hz := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,← mul_assoc,mul_pow,hδ] at hz
  exact hz.trans_eq (mul_assoc _ _ _).symm

end Mott

