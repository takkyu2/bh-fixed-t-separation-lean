module

public import Sweep.GeoData

/-! # Kernel verification of all six exits at all reachable states -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


theorem batch_rows (t : Table) (n a m : ℕ) (h : batch t n a m = true) :
    ∀ i, a ≤ i → i < a + m → checkRow t n i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [batch,Bool.and_eq_true] at h
    intro i hi he
    rcases eq_or_ne i (a+m) with rfl|hne
    · exact h.1
    exact ih h.2 i hi (by omega)

def VerifiedTo (t : Table) (n a : ℕ) := ∀ i, i < a → checkRow t n i = true

theorem extend {t : Table} {n a : ℕ} (ha : VerifiedTo t n a) (m : ℕ)
    (h : batch t n a m = true) : VerifiedTo t n (a+m) := by
  intro i hi
  rcases lt_or_ge i a with h|h'
  · exact ha i h
  exact batch_rows _ _ _ _ h i h' hi

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem run0 : VerifiedTo witness size 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem run24 : VerifiedTo witness size 24 :=
  extend run0 24 (by decide +kernel)

theorem run48 : VerifiedTo witness size 48 :=
  extend run24 24 (by decide +kernel)

theorem run72 : VerifiedTo witness size 72 :=
  extend run48 24 (by decide +kernel)

theorem run96 : VerifiedTo witness size 96 :=
  extend run72 24 (by decide +kernel)

theorem run120 : VerifiedTo witness size 120 :=
  extend run96 24 (by decide +kernel)

theorem run144 : VerifiedTo witness size 144 :=
  extend run120 24 (by decide +kernel)

theorem run168 : VerifiedTo witness size 168 :=
  extend run144 24 (by decide +kernel)

theorem run192 : VerifiedTo witness size 192 :=
  extend run168 24 (by decide +kernel)

theorem run216 : VerifiedTo witness size 216 :=
  extend run192 24 (by decide +kernel)

theorem run240 : VerifiedTo witness size 240 :=
  extend run216 24 (by decide +kernel)

theorem run264 : VerifiedTo witness size 264 :=
  extend run240 24 (by decide +kernel)

theorem run288 : VerifiedTo witness size 288 :=
  extend run264 24 (by decide +kernel)

theorem run312 : VerifiedTo witness size 312 :=
  extend run288 24 (by decide +kernel)

theorem run336 : VerifiedTo witness size 336 :=
  extend run312 24 (by decide +kernel)

theorem run360 : VerifiedTo witness size 360 :=
  extend run336 24 (by decide +kernel)

theorem run384 : VerifiedTo witness size 384 :=
  extend run360 24 (by decide +kernel)

theorem run408 : VerifiedTo witness size 408 :=
  extend run384 24 (by decide +kernel)

theorem run432 : VerifiedTo witness size 432 :=
  extend run408 24 (by decide +kernel)

theorem run456 : VerifiedTo witness size 456 :=
  extend run432 24 (by decide +kernel)

theorem run480 : VerifiedTo witness size 480 :=
  extend run456 24 (by decide +kernel)

theorem run504 : VerifiedTo witness size 504 :=
  extend run480 24 (by decide +kernel)

theorem run528 : VerifiedTo witness size 528 :=
  extend run504 24 (by decide +kernel)

theorem run552 : VerifiedTo witness size 552 :=
  extend run528 24 (by decide +kernel)

theorem run576 : VerifiedTo witness size 576 :=
  extend run552 24 (by decide +kernel)

theorem run600 : VerifiedTo witness size 600 :=
  extend run576 24 (by decide +kernel)

theorem run624 : VerifiedTo witness size 624 :=
  extend run600 24 (by decide +kernel)

theorem run648 : VerifiedTo witness size 648 :=
  extend run624 24 (by decide +kernel)

theorem run672 : VerifiedTo witness size 672 :=
  extend run648 24 (by decide +kernel)

theorem run696 : VerifiedTo witness size 696 :=
  extend run672 24 (by decide +kernel)

theorem run720 : VerifiedTo witness size 720 :=
  extend run696 24 (by decide +kernel)

theorem run744 : VerifiedTo witness size 744 :=
  extend run720 24 (by decide +kernel)

theorem run768 : VerifiedTo witness size 768 :=
  extend run744 24 (by decide +kernel)

theorem run792 : VerifiedTo witness size 792 :=
  extend run768 24 (by decide +kernel)

theorem run816 : VerifiedTo witness size 816 :=
  extend run792 24 (by decide +kernel)

theorem run840 : VerifiedTo witness size 840 :=
  extend run816 24 (by decide +kernel)

theorem run864 : VerifiedTo witness size 864 :=
  extend run840 24 (by decide +kernel)

theorem run888 : VerifiedTo witness size 888 :=
  extend run864 24 (by decide +kernel)

theorem run912 : VerifiedTo witness size 912 :=
  extend run888 24 (by decide +kernel)

theorem run936 : VerifiedTo witness size 936 :=
  extend run912 24 (by decide +kernel)

theorem run960 : VerifiedTo witness size 960 :=
  extend run936 24 (by decide +kernel)

theorem run984 : VerifiedTo witness size 984 :=
  extend run960 24 (by decide +kernel)

theorem run1008 : VerifiedTo witness size 1008 :=
  extend run984 24 (by decide +kernel)

theorem run1032 : VerifiedTo witness size 1032 :=
  extend run1008 24 (by decide +kernel)

theorem run1056 : VerifiedTo witness size 1056 :=
  extend run1032 24 (by decide +kernel)

theorem run1080 : VerifiedTo witness size 1080 :=
  extend run1056 24 (by decide +kernel)

theorem run1104 : VerifiedTo witness size 1104 :=
  extend run1080 24 (by decide +kernel)

theorem run1128 : VerifiedTo witness size 1128 :=
  extend run1104 24 (by decide +kernel)

theorem run1152 : VerifiedTo witness size 1152 :=
  extend run1128 24 (by decide +kernel)

theorem run1176 : VerifiedTo witness size 1176 :=
  extend run1152 24 (by decide +kernel)

theorem run1200 : VerifiedTo witness size 1200 :=
  extend run1176 24 (by decide +kernel)

theorem run1224 : VerifiedTo witness size 1224 :=
  extend run1200 24 (by decide +kernel)

theorem run1248 : VerifiedTo witness size 1248 :=
  extend run1224 24 (by decide +kernel)

theorem run1272 : VerifiedTo witness size 1272 :=
  extend run1248 24 (by decide +kernel)

theorem run1296 : VerifiedTo witness size 1296 :=
  extend run1272 24 (by decide +kernel)

theorem run1320 : VerifiedTo witness size 1320 :=
  extend run1296 24 (by decide +kernel)

theorem run1344 : VerifiedTo witness size 1344 :=
  extend run1320 24 (by decide +kernel)

theorem run1368 : VerifiedTo witness size 1368 :=
  extend run1344 24 (by decide +kernel)

theorem run1392 : VerifiedTo witness size 1392 :=
  extend run1368 24 (by decide +kernel)

theorem run1416 : VerifiedTo witness size 1416 :=
  extend run1392 24 (by decide +kernel)

theorem run1440 : VerifiedTo witness size 1440 :=
  extend run1416 24 (by decide +kernel)

theorem run1464 : VerifiedTo witness size 1464 :=
  extend run1440 24 (by decide +kernel)

theorem run1488 : VerifiedTo witness size 1488 :=
  extend run1464 24 (by decide +kernel)

theorem run1512 : VerifiedTo witness size 1512 :=
  extend run1488 24 (by decide +kernel)

theorem run1536 : VerifiedTo witness size 1536 :=
  extend run1512 24 (by decide +kernel)

theorem run1560 : VerifiedTo witness size 1560 :=
  extend run1536 24 (by decide +kernel)

theorem run1584 : VerifiedTo witness size 1584 :=
  extend run1560 24 (by decide +kernel)

theorem run1608 : VerifiedTo witness size 1608 :=
  extend run1584 24 (by decide +kernel)

theorem run1632 : VerifiedTo witness size 1632 :=
  extend run1608 24 (by decide +kernel)

theorem run1656 : VerifiedTo witness size 1656 :=
  extend run1632 24 (by decide +kernel)

theorem run1680 : VerifiedTo witness size 1680 :=
  extend run1656 24 (by decide +kernel)

theorem run1704 : VerifiedTo witness size 1704 :=
  extend run1680 24 (by decide +kernel)

theorem run1728 : VerifiedTo witness size 1728 :=
  extend run1704 24 (by decide +kernel)

theorem run1752 : VerifiedTo witness size 1752 :=
  extend run1728 24 (by decide +kernel)

theorem run1776 : VerifiedTo witness size 1776 :=
  extend run1752 24 (by decide +kernel)

theorem run1800 : VerifiedTo witness size 1800 :=
  extend run1776 24 (by decide +kernel)

theorem run1824 : VerifiedTo witness size 1824 :=
  extend run1800 24 (by decide +kernel)

theorem run1848 : VerifiedTo witness size 1848 :=
  extend run1824 24 (by decide +kernel)

theorem run1872 : VerifiedTo witness size 1872 :=
  extend run1848 24 (by decide +kernel)

theorem run1896 : VerifiedTo witness size 1896 :=
  extend run1872 24 (by decide +kernel)

theorem run1920 : VerifiedTo witness size 1920 :=
  extend run1896 24 (by decide +kernel)

theorem run1944 : VerifiedTo witness size 1944 :=
  extend run1920 24 (by decide +kernel)

theorem run1968 : VerifiedTo witness size 1968 :=
  extend run1944 24 (by decide +kernel)

theorem run1992 : VerifiedTo witness size 1992 :=
  extend run1968 24 (by decide +kernel)

theorem run2016 : VerifiedTo witness size 2016 :=
  extend run1992 24 (by decide +kernel)

theorem run2040 : VerifiedTo witness size 2040 :=
  extend run2016 24 (by decide +kernel)

theorem run2064 : VerifiedTo witness size 2064 :=
  extend run2040 24 (by decide +kernel)

theorem run2088 : VerifiedTo witness size 2088 :=
  extend run2064 24 (by decide +kernel)

theorem run2112 : VerifiedTo witness size 2112 :=
  extend run2088 24 (by decide +kernel)

theorem run2136 : VerifiedTo witness size 2136 :=
  extend run2112 24 (by decide +kernel)

theorem run2160 : VerifiedTo witness size 2160 :=
  extend run2136 24 (by decide +kernel)

theorem run2184 : VerifiedTo witness size 2184 :=
  extend run2160 24 (by decide +kernel)

theorem run2208 : VerifiedTo witness size 2208 :=
  extend run2184 24 (by decide +kernel)

theorem run2232 : VerifiedTo witness size 2232 :=
  extend run2208 24 (by decide +kernel)

theorem run2256 : VerifiedTo witness size 2256 :=
  extend run2232 24 (by decide +kernel)

theorem run2280 : VerifiedTo witness size 2280 :=
  extend run2256 24 (by decide +kernel)

theorem run2304 : VerifiedTo witness size 2304 :=
  extend run2280 24 (by decide +kernel)

theorem run2328 : VerifiedTo witness size 2328 :=
  extend run2304 24 (by decide +kernel)

theorem run2352 : VerifiedTo witness size 2352 :=
  extend run2328 24 (by decide +kernel)

theorem run2358 : VerifiedTo witness size 2358 :=
  extend run2352 6 (by decide +kernel)

theorem verified : VerifiedTo witness size size := run2358

end Sweep.Geo
