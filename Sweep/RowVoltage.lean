module

public import Sweep.ContactPath

/-! # A common voltage on the torus using an interior row of a strip -/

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
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}


def probeAt (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ)
    (i₀ : Fin (M+1)) (s : Site L) :=
  markPort D.π (onset B α b (i₀,0)) (B.localName E D.π b s)

def stripValue (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ)
    (i₀ : Fin (M+1)) (s : Site L) :=
  D.incoming (D.probeAt E b α i₀ s) - chartJump 2 D.axis s (B.chart.dest (D.probeAt E b α i₀ s))

def reachSite (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ)
    (i₀ : Fin (M+1)) (R : ℕ) (s : Site L) :=
  ∃ t, (B.BlockSite E b t ∧ D.placed α b (i₀,0) (D.tagAt E b t)) ∧ around R s t

def nearest (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ)
    (i₀ : Fin (M+1)) (R : ℕ) (s : Site L) :=
  if h : D.reachSite E b α i₀ R s then h.choose else s

def lineValue (E : Weeks κ l₀ m) (b : Fin (κ+1)) (α : Stamp N M ≃ τ)
    (i₀ : Fin (M+1)) (R : ℕ) (s : Site L) :=
  D.stripValue E b α i₀ (D.nearest E b α i₀ R s) - chartJump R D.axis s (D.nearest E b α i₀ R s)

omit [NeZero L] [Fintype τ] [NeZero (3*H)] in
theorem nearest_ok (hf : D.reachSite E b α i₀ R s) :
    (B.BlockSite E b (D.nearest E b α i₀ R s) ∧
      D.placed α b (i₀,0) (D.tagAt E b (D.nearest E b α i₀ R s))) ∧
      around R s (D.nearest E b α i₀ R s) := by
  rw [nearest,dite_eq_left hf]
  exact hf.choose_spec

omit [NeZero (3*H)] in
theorem site_voltage (ho : StripOrder B E α) (ht : B.BlockSite E b t)
    (hs : cushioned 2 δ t) (hL : 4 < L) (i₀ : Fin (M+1)) :
    D.stripValue E b α i₀ t - gauge D.axis δ t =
      D.rowVoltage α b δ (i₀,0) (D.tagAt E b t) := by
  have hh := D.near_exit ho.frame ht (ho.slot b (i₀,0))
  rw [stripValue,probeAt,chartJump_sub (separated_local hs hh) hL,rowVoltage,tagAt,Lane.view_join,
    reading,relative]
  ring

omit [NeZero (3*H)] in
theorem line_lift (ho : StripOrder B E α) (hf : D.reachSite E b α i₀ R s)
    (hs : cushioned (2+R) δ s) (hl : 2*R < L) (hL : 4 < L) :
    D.lineValue E b α i₀ R s - gauge D.axis δ s =
      D.rowVoltage α b δ (i₀,0) (D.tagAt E b (D.nearest E b α i₀ R s)) := by
  obtain ⟨hu,ha⟩ := D.nearest_ok hf
  have hm := ha.lift (hs.mono (by omega))
  have hh : cushioned 2 δ (D.nearest E b α i₀ R s) := by
    intro j
    have := hs j; have h' := hm j
    unfold coords at h'
    omega
  rw [lineValue,chartJump_sub hm hl,← D.site_voltage ho hu.1 hh hL]
  ring

omit [Fintype τ] in
theorem find_near (hi₀ : i₀ ≠ 0) (ho : StripOrder B E α) (hz : ℓ.zoned L)
    {w : Point → τ → Chime (3*H)}
    (hp : B.Guarded E b α D.aligned g δ w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    D.reachSite E b α i₀ (ℓ.B/16) s := by
  let F := B.stageAt E b α D.aligned g δ w (Lane.next κ (Mott.turn D.π))
  let x := coords (s-δ)
  have hr := ℓ.room
  have hg := ℓ.gap
  have hq := quiet_bound (F := F) (by omega : 8*ℓ.B ≤ H) g.side
    (fun X h => (hp.fit X h i₀ hi₀).sparse) hx
  let f : Fin (27*ℓ.K+1) → Point := fun i j => x j + i.val
  have hi : Function.Injective f := fun i j he => Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (i : Fin (27*ℓ.K+1)) : Near (ℓ.B/16) x (f i) := by
    intro j; unfold f; omega
  by_contra he
  let P : Finset (Port ((κ+1)*p) N M) := {Lane.initial κ N M D.root}
  have hs : univ.image f ⊆ (ball (8*ℓ.B) x).filter (F.dark P D.c i₀) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have hy := (hn i).mono (by omega : ℓ.B/16 ≤ 8*ℓ.B)
    have hk := hx _ hy
    have hz' := hz _ hk.1
    refine mem_filter.mpr ⟨mem_ball.mpr hy,fun h => he ⟨wrap L (f i)+δ,⟨?_,?_⟩,?_⟩⟩
    · exact (hp.shows _ hk).1 _ (local_window hz')
    · exact (D.present_iff ho.full (i₀,0) b (B.localName E D.π b (wrap L (f i)+δ))).mpr h
    apply close_around (δ := δ)
    rw [add_sub_cancel_right,coords_wrap (fun j => by have := hz'.inner g.side j; omega)]
    exact hn i
  have hl := (card_le_card hs).trans hq
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hl
  omega

end Mott.Wind.Signal

