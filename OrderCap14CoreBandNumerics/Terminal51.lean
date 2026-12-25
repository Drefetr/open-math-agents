import OrderCap14CoreBandNumerics

namespace Order85Numerics.Cap14CoreBand.Terminal51

open Order85Numerics.Cap14Band (Prices Potential gapCount)

def prices : Prices := ⟨125, 4, 105, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins85 : (List.range (gapCount 85 51)).all
    (marginEntry 85 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins86 : (List.range (gapCount 86 51)).all
    (marginEntry 86 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins87 : (List.range (gapCount 87 51)).all
    (marginEntry 87 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins88 : (List.range (gapCount 88 51)).all
    (marginEntry 88 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins89 : (List.range (gapCount 89 51)).all
    (marginEntry 89 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins90 : (List.range (gapCount 90 51)).all
    (marginEntry 90 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins91 : (List.range (gapCount 91 51)).all
    (marginEntry 91 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins92 : (List.range (gapCount 92 51)).all
    (marginEntry 92 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins93 : (List.range (gapCount 93 51)).all
    (marginEntry 93 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins94 : (List.range (gapCount 94 51)).all
    (marginEntry 94 51 prices (fun _ => (0,0))) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins95 : (List.range (gapCount 95 51)).all
    (marginEntry 95 51 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 1) (by decide)
  intro i hi
  rcases (show i = 0 by omega) with rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins96 : (List.range (gapCount 96 51)).all
    (marginEntry 96 51 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 1) (by decide)
  intro i hi
  rcases (show i = 0 by omega) with rfl <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem margins97 : (List.range (gapCount 97 51)).all
    (marginEntry 97 51 prices (fun _ => (0,0))) = true := by
  apply margins_of_slices (b := 1) (by decide)
  intro i hi
  rcases (show i = 0 by omega) with rfl <;> decide +kernel

def certificate : OrdinaryCertificate 51 prices where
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

end Order85Numerics.Cap14CoreBand.Terminal51
