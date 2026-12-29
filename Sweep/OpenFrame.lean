module

public import Sweep.DoubleAvoid
public import Winding.Bootstrap

/-! # Voltage comparison between interior sections of the open strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind

open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}


structure OpenFrame (F : Atlas ι p N M H) (ℓ : Layout H) (Y : Survey (Port p N M))
    (P : Finset (Port p N M)) (c : Toss ι) (G : ℕ → Point → Prop) : Prop where
  inspect : F.OpenInspect ℓ.B ℓ.K Y
  range : Y.limit*ℓ.B+8*ℓ.B ≤ H
  cuts : OnCuts P
  layers : Layered ℓ.b ℓ.d G
  fit : ∀ i, i ≠ 0 → ∀ X, G 0 X → F.OpenRow ℓ.B ℓ.K ℓ.a P c i X

theorem OpenFrame.place (h : OpenFrame F ℓ Y P c G) : Atlas.Room H ℓ.B ℓ.K Y :=
  ⟨ℓ.speed,ℓ.room,ℓ.gap,h.range⟩

variable [Fintype ι] (I : Current Y F.machine P c)

theorem OpenFrame.deviation (h : OpenFrame F ℓ Y P c G) (hi : i ≠ 0) {V : Finset E} {f : E → Point}
    {D : ℝ} (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hf : ∀ v ∈ V, F.sampleAt ℓ Y P c G i (f v)) :
    ∑ v ∈ V, (F.value I i (f v) - levelAt I ℓ G i)^2 ≤ ℓ.cost * D * rowDebit I i :=
  difference (h.inspect.terrain h.place (h.fit i hi) I h.cuts) h.layers hd hs hf (bill_sum I i)

section
variable {D : Switches ι (Port p N M)} {t : ℕ} {f : Site t → Fin p}
  {a₀ : Stamp N M → Chime t} {Q : Picker ι (Stamp N M)}
  {w : Toss (Fin (N+1))} {u : Site t}

omit [Fintype ι] in
theorem inner_hop (h : OpenView D f a₀ Q) (hi : i ≠ Fin.last M) (hw : Q.Fits (scanRow i) c w)
    (hs : Slow (forwardList a₀ i) B) (hu : Interior u (B+2)) :
    D.run c (person f i (filmWord a₀ i w) u (Fin.last N)) =
      (cut _ (finRotate _ i), f (ride (filmWord a₀ i w) u)) := by
  let A := filmWord a₀ i w
  have hl : N < A.length := by simp [A,filmWord,realized]
  have hx : Slow (A.map Prod.fst) B := by
    unfold A; rw [filmWord,realized_marks]; exact hs
  have he := h.rule _ _ (hu.shift (Nat.add_le_add_right (hx.prefix N u) 2)) c _
    (hw (Fin.last N)) (fun h' => hi (congrArg Prod.fst h'))
  have hh : A = A.take N ++ [A[N]] := by
    rw [← List.take_succ_eq_append_getElem hl]
    exact (List.take_of_length_le (by simp [A,filmWord,realized])).symm
  change D.run c ((i,Fin.last N),f (ride (A.take N) u)) =
    (tick N M (i,Fin.last N),f (act (a₀ (i,Fin.last N)) (w (Fin.last N))
      (ride (A.take N) u))) at he
  rw [tick_edge] at he
  refine he.trans ?_
  change (_,f _) = (_,f (ride A u))
  have hj : A[N] = (a₀ (i,Fin.last N),w (Fin.last N)) := filmWord_at (l := Fin.last N) hl
  conv_rhs => rw [hh,ride_append,hj]
  rfl

theorem inner_travel (h : OpenView D f a₀ Q) (hi : i ≠ Fin.last M) (hc : Clocked D)
    (I : Current Y D P c) (hp : OnCuts P)
    (hw : Q.Fits (scanRow i) c w) (hs : Slow (forwardList a₀ i) B)
    (hu : Interior u (B+2))
    (hn : (cut N (finRotate _ i),f (ride (filmWord a₀ i w) u)) ∉ Y.starts) :
    I.outflow (cut _ (finRotate _ i), f (ride (filmWord a₀ i w) u)) - I.outflow (cut _ i,f u) ≤
      Real.sqrt (flight B * I.debit (cut _ i,f u)) := by
  let d := Real.sqrt (2*I.debit (cut _ i,f u))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : d^2 = 2*I.debit (cut _ i,f u) :=
    Real.sq_sqrt (mul_nonneg zero_le_two (I.debit_nonneg _))
  have ho := h.observe hc hw hs
  have h₁ := ho.drift I hp hu hd he.ge (Fin.last N)
  have h₂ := I.delta (z := person f i (filmWord a₀ i w) u (Fin.last N)) hd
    (by rw [(ho.move u hu).start,he])
  rw [inner_hop h hi hw hs hu] at h₂
  have ht : Real.sqrt (flight B * I.debit (cut _ i,f u)) = ((B:ℝ)+1)*d := by
    rw [flight,mul_assoc,← he,← mul_pow,Real.sqrt_sq (by positivity)]
  rw [ht]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,step_end I hn]

end
end Mott.Wind

