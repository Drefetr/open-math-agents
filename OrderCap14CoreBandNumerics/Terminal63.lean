import OrderCap14CoreBandNumerics
import OrderCap14BandNumerics.Terminal63

namespace Order85Numerics.Cap14CoreBand.Terminal63

open Order85Numerics.Cap14Band (Prices Potential gapCount)

def prices : Prices := ⟨235, 5, 197, 3, 210, 14, 113, 32⟩

def potential : Potential 63 57 44 32 :=
  Cap14Band.Terminal63.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins85 : (List.range (gapCount 85 63)).all
    (marginEntry 85 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins86 : (List.range (gapCount 86 63)).all
    (marginEntry 86 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins87 : (List.range (gapCount 87 63)).all
    (marginEntry 87 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins88 : (List.range (gapCount 88 63)).all
    (marginEntry 88 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins89 : (List.range (gapCount 89 63)).all
    (marginEntry 89 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins90 : (List.range (gapCount 90 63)).all
    (marginEntry 90 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins91 : (List.range (gapCount 91 63)).all
    (marginEntry 91 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins92 : (List.range (gapCount 92 63)).all
    (marginEntry 92 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins93 : (List.range (gapCount 93 63)).all
    (marginEntry 93 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins94 : (List.range (gapCount 94 63)).all
    (marginEntry 94 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 12) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins95 : (List.range (gapCount 95 63)).all
    (marginEntry 95 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 13) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins96 : (List.range (gapCount 96 63)).all
    (marginEntry 96 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 13) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins97 : (List.range (gapCount 97 63)).all
    (marginEntry 97 63 prices potential.rows) = true := by
  apply margins_of_slices (b := 13) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def certificate : Certificate 63 prices where
  potential := potential
  margins := by
    intro n lo hi order
    rcases (show n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact margins85
    · exact margins86
    · exact margins87
    · exact margins88
    · exact margins89
    · exact margins90
    · exact margins91
    · exact margins92
    · exact margins93
    · exact margins94
    · exact margins95
    · exact margins96
    · exact margins97

end Order85Numerics.Cap14CoreBand.Terminal63
