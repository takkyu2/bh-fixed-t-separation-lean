module

public import Sweep.DeckWindow

/-! # Local detours with a retained interior section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v w v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

def reliableOn (A : Deck B N M l₀) (H V : ℕ) (δ s : Site L) (a : Fin ((κ+1)*p)) :=
  D.nearbyLabel A.weeks A.band H δ s a ∧ (D.railOn A a).card ≤ V

theorem row_track_rep (hw : Observed (D.service A.label) D.c f A.row word V)
    (hf : ∀ q, Interior q 2 → D.reliableOn A H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.placed A.label A.band (A.row,0) (f u)) (l : Fin (N+1)) :
    D.presentOn A H V s (A.row,l) (f (ride (word.take l.val) u)) ∧
    D.familyOn A H V s (encounters (word.take l.val) u) (D.stationOn A δ (A.row,0) (f u))
      (D.stationOn A δ (A.row,l) (f (ride (word.take l.val) u))) := by
  have hu' (l : Fin (N+1)) := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  induction l using Fin.induction with
  | zero =>
    obtain ⟨ha,hc⟩ := hf _ (hu.mono (by omega))
    simp only [Fin.val_zero,List.take_zero,ride,Perm.one_apply,encounters]
    exact ⟨D.row_retain_active ha hc hh,Cert.Rep.same ..⟩
  | succ l ih =>
    have hn : l.castSucc.val < word.length := by rw [hw.len]; exact l.castSucc.isLt
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    have h₂ : serial ((A.row,l.castSucc) : Stamp N M) + 1 = serial ((A.row,l.succ) : Stamp N M) := by
      simp [serial_val]; omega
    have he := congrArg Prod.snd ((hw.move _ hu).step l)
    have ha := hu' l.castSucc
    have hb := hu' l.succ
    have hz : D.presentOn A H V s (A.row,l.succ) (f (ride (word.take l.succ.val) u)) ∧
        D.familyOn A H V s (Chime.toll word[l.castSucc.val].1 (ride (word.take l.castSucc.val) u))
          (D.stationOn A δ (A.row,l.castSucc) (f (ride (word.take l.castSucc.val) u)))
          (D.stationOn A δ (A.row,l.succ) (f (ride (word.take l.succ.val) u))) := by
      unfold Chime.toll
      split
      next hm =>
        obtain ⟨j,hj⟩ := (hw.gate _ hn _ hu).mp hm
        exact D.row_pass_rep h₂ ha.1.clear hb.1.clear ih.1 (D.row_links_mem ha.1 ha.2 hj) hj he
      next hm =>
        exact D.row_skip_rep h₂ ha.1.clear ih.1 (not_exists.mp (mt (hw.gate _ hn _ hu).mpr hm)) he
    refine ⟨hz.1,?_⟩
    rw [h₁,encounters_take _ _ hn]
    exact ih.2.trans hz.2

theorem row_drift_rep (hw : Observed (D.service A.label) D.c f A.row word V)
    (hf : ∀ q, Interior q 2 → D.reliableOn A H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.placed A.label A.band (A.row,0) (f u)) (l : Fin (N+1)) :
    D.presentOn A H V s (A.row,l) (f (ride (word.take l.val) u)) ∧
    D.familyOn A H V s V (D.stationOn A δ (A.row,0) (f u)) (D.stationOn A δ (A.row,l) (f (ride (word.take l.val) u))) := by
  have he := D.row_track_rep hw hf hu hh l
  exact ⟨he.1,he.2.bound ((hw.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact Chime.charge _ _))⟩

theorem row_contact_rep (hw : Observed (D.service A.label) D.c f A.row word V)
    (hf : ∀ q, Interior q 2 → D.reliableOn A H V δ s (f q))
    (hu : Interior u (V+2)) (hq : Interior q (V+2))
    (hh : D.placed A.label A.band (A.row,0) (f u)) (hh' : D.placed A.label A.band (A.row,0) (f q)) (hm : Contact word u q) :
    D.familyOn A H V s (2*V+2) (D.stationOn A δ (A.row,0) (f u)) (D.stationOn A δ (A.row,0) (f q)) := by
  obtain ⟨l,j,ha,hb⟩ := hw.find_contact hu hq hm
  obtain ⟨hr,hu'⟩ := D.row_drift_rep hw hf hu hh l
  obtain ⟨hr',hq'⟩ := D.row_drift_rep hw hf hq hh' l
  have hv := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  have hz := hf _ (hq.shift (Nat.add_le_add_right (hw.pace.prefix l.val q) 2))
  have hg := D.row_meet_rep (D.row_links_mem hv.1 hv.2 ha) hv.1.clear hz.1.clear hr hr' ha hb
  exact ((hu'.trans hg).trans hq'.symm).bound (by omega)

theorem row_detour_rep [NeZero T]
    (hv : OpenView (D.service A.label) f histo P) (hc : Clocked (D.service A.label))
    (hf : ∀ q, Interior q 2 → D.nearbyLabel A.weeks A.band H δ s (f q))
    (hs : Slow (forwardList histo A.row) V) (hw : Working histo P (scanRow A.row) k₀ a₀ D.c)
    (hu : Interior u (9*V+2)) (hq : separation u q ≤ V)
    (hm : D.placed A.label A.band (A.row,0) (f u)) (hm' : D.placed A.label A.band (A.row,0) (f q))
    {S : Finset (Site T)} (ha : S.card+2 ≤ k₀)
    (he : ∀ v, separation u v ≤ 8*V → (v ∈ S ↔ ¬D.placed A.label A.band (A.row,0) (f v))) :
    D.familyOn A H V s (Cert.price V a₀ (2*V+2)) (D.stationOn A δ (A.row,0) (f u)) (D.stationOn A δ (A.row,0) (f q)) := by
  obtain ⟨y,hp,hg⟩ := hw
  have hw' := hv.observe hc hp hs
  let W := fun v => separation u v ≤ 8*V ∧ D.placed A.label A.band (A.row,0) (f v)
  have hf' (z) (hz : Interior z 2) : D.reliableOn A H V δ s (f z) :=
    ⟨hf _ hz,D.row_rail_short A hv hs hz⟩
  have hh (v z) (hv : W v) (hz : W z) (hc' : Contact (filmWord histo A.row y) v z) :
      D.familyOn A H V s (2*V+2) (D.stationOn A δ (A.row,0) (f v)) (D.stationOn A δ (A.row,0) (f z)) := by
    have hv' := hv.1
    have hz' := hz.1
    exact D.row_contact_rep hw' hf' (hu.shift (by omega)) (hu.shift (by omega)) hv.2 hz.2 hc'
  have h₁ : u ∉ S := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ S := fun h => (he q (by omega)).mp h hm'
  exact Cert.detour (F := fun v => D.stationOn A δ (A.row,0) (f v)) hg hw'.pace hh ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq

end Mott.Wind.Signal

