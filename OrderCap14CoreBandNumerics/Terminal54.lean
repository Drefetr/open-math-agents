import OrderCap14CoreBandNumerics
import OrderCap14BandNumerics.Terminal54

namespace Order85Numerics.Cap14CoreBand.Terminal54

open Order85Numerics.Cap14Band (Prices Potential gapCount)

def prices : Prices := ⟨148, 1, 142, 0, 146, 13, 57, 60⟩

def potential : Potential 54 54 52 60 :=
  Cap14Band.Terminal54.potential

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins85 : (List.range (gapCount 85 54)).all
    (marginEntry 85 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins86 : (List.range (gapCount 86 54)).all
    (marginEntry 86 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins87 : (List.range (gapCount 87 54)).all
    (marginEntry 87 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins88 : (List.range (gapCount 88 54)).all
    (marginEntry 88 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins89 : (List.range (gapCount 89 54)).all
    (marginEntry 89 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins90 : (List.range (gapCount 90 54)).all
    (marginEntry 90 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins91 : (List.range (gapCount 91 54)).all
    (marginEntry 91 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins92 : (List.range (gapCount 92 54)).all
    (marginEntry 92 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins93 : (List.range (gapCount 93 54)).all
    (marginEntry 93 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins94 : (List.range (gapCount 94 54)).all
    (marginEntry 94 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins95 : (List.range (gapCount 95 54)).all
    (marginEntry 95 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 4) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins96 : (List.range (gapCount 96 54)).all
    (marginEntry 96 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 4) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins97 : (List.range (gapCount 97 54)).all
    (marginEntry 97 54 prices potential.rows) = true := by
  apply margins_of_slices (b := 4) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide +kernel

def certificate : Certificate 54 prices where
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

end Order85Numerics.Cap14CoreBand.Terminal54
