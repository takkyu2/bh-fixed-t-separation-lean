module

public import Sweep.OpenView

/-! # Local invariants on the physical strands and their free contacts -/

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

variable {w : List (Ringing T)} {y : Toss (Fin (N+1))} {l : Fin (N+1)}

variable {B : ℕ} {d : ℝ} {q : Site T}


def DyeAt {α ι : Type} [DecidableEq ι] (D : Switches ι α) (P : Finset α)
    (c : Toss ι) (v : α → ℝ) (z : α) :=
  Live (D.run c) P z → v (D.run c z) = v z ∧ v ((D.run c).symm z) = v z ∧
    ∀ i z', InputOf D i z → InputOf D i z' → Live (D.run c) P z' → v z' = v z

variable {a₀ : Port p N M → ℝ}

theorem Motion.fixed (hm : Motion D c f i w u)
    (hb : Live (D.run c) P₀ (cut _ i,f u))
    (ht : ∀ l : Fin (N+1), DyeAt D P₀ c a₀ (person f i w u l)) (l : Fin (N+1)) :
    Live (D.run c) P₀ (person f i w u l) ∧ a₀ (person f i w u l) = a₀ (cut _ i,f u) := by
  induction l using Fin.induction with
  | zero => simpa using hb
  | succ l ih =>
    rw [← hm.step,live_step]
    exact ⟨ih.1,((ht _ ih.1).1).trans ih.2⟩

theorem OpenView.fixed [NeZero T] (H : OpenView D f x P)
    (hc : Clocked D) (hs : Slow (forwardList x i) B) (hw : Working x P (scanRow i) k a c)
    (hu : Interior u (9*B+2)) (hq : separation u q ≤ B)
    (hm : Live (D.run c) P₀ (cut _ i,f u)) (hm' : Live (D.run c) P₀ (cut _ i,f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k)
    (he : ∀ v, separation u v ≤ 8*B → (v ∈ A ↔ ¬Live (D.run c) P₀ (cut _ i,f v)))
    (ht : ∀ t v, separation u v ≤ 9*B → DyeAt D P₀ c a₀ (t,f v)) :
    a₀ (cut _ i,f u) = a₀ (cut _ i,f q) := by
  obtain ⟨y,hf,hg⟩ := hw
  have ho := H.observe hc hf hs
  let W := fun v => separation u v ≤ 8*B ∧ Live (D.run c) P₀ (cut N i,f v)
  have hd (v) (hv : W v) (l : Fin (N+1)) :
      DyeAt D P₀ c a₀ (person f i (filmWord x i y) v l) := by
    apply ht
    have h₁ := ho.pace.prefix l.val v
    have h₂ := hv.1
    exact (sep_triangle _ v _).trans (by omega)
  have hh : Bound (filmWord x i y) W (fun v => a₀ (cut _ i,f v)) 0 := by
    intro v z hv hz hc'
    have hv' := hv.1
    have hz' := hz.1
    have hb : Interior v (B+2) := hu.shift (by omega)
    have hd' : Interior z (B+2) := hu.shift (by omega)
    obtain ⟨l,r,h₁,h₂⟩ := ho.find_contact hb hd' hc'
    obtain ⟨hw₁,hv₁⟩ := (ho.move _ hb).fixed hv.2 (hd v hv) l
    obtain ⟨hw₂,hv₂⟩ := (ho.move _ hd').fixed hz.2 (hd z hz) l
    dsimp only
    rw [← hv₁,← hv₂,(hd v hv l hw₁).2.2 r _ h₁ h₂ hw₂,sub_self,abs_zero]
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  have hv := hg.detour ho.pace le_rfl hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq
  simpa [sub_eq_zero] using hv

end Mott
