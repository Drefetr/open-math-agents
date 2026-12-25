import OrderCap14CoreBandNumerics

namespace Order85Numerics.Cap14CoreBand.Terminal53

open Order85Numerics.Cap14Band (Prices Potential gapCount)

def prices : Prices := ⟨139, 5, 112, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins85 : (List.range (gapCount 85 53)).all
    (marginEntry 85 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins86 : (List.range (gapCount 86 53)).all
    (marginEntry 86 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins87 : (List.range (gapCount 87 53)).all
    (marginEntry 87 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins88 : (List.range (gapCount 88 53)).all
    (marginEntry 88 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins89 : (List.range (gapCount 89 53)).all
    (marginEntry 89 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins90 : (List.range (gapCount 90 53)).all
    (marginEntry 90 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins91 : (List.range (gapCount 91 53)).all
    (marginEntry 91 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins92 : (List.range (gapCount 92 53)).all
    (marginEntry 92 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins93 : (List.range (gapCount 93 53)).all
    (marginEntry 93 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins94 : (List.range (gapCount 94 53)).all
    (marginEntry 94 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 2) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins95 : (List.range (gapCount 95 53)).all
    (marginEntry 95 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins96 : (List.range (gapCount 96 53)).all
    (marginEntry 96 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins97 : (List.range (gapCount 97 53)).all
    (marginEntry 97 53 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 3) (by decide)
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> decide +kernel

def certificate : OrdinaryCertificate 53 prices where
  unpriced := rfl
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

end Order85Numerics.Cap14CoreBand.Terminal53
