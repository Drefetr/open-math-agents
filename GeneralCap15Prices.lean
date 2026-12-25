import GeneralDirectPrices

/-!
The two energy prices and thirteen width prices at cap fifteen.
Each one checks all 3,966 local patterns, including marked degrees
two, three and four. Neither the search nor a linear solver is used
by the verifier.
-/
namespace Erdos151.GeneralLower.PaidDeletion.Direct15

open DirectBand

/-- The equivalence with the maximum over all allowed repair groups
is checked in the graph adapter. -/
def bill (d b : Nat) : Nat :=
  if d = 15 then 30 else
    max (510 - 32*d + (d-b-6))
      (if d = 10 then 202-5*b else if d = 11 then 179-5*b else
       if d = 12 then 156-5*b else if d = 13 then 104-2*b else 0)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def energy34 : WalkPrice := ⟨34,0,0,13,0,0,200,330,433,366,110⟩

theorem energy34_checked : energy34.valid 15 95 bill = true := by decide +kernel

def energy44 : WalkPrice := ⟨44,0,0,42,11,0,500,1023,959,545,624⟩

theorem energy44_checked : energy44.valid 15 95 bill = true := by decide +kernel

def width24 : WalkPrice := ⟨24,50,5,0,3,1,130,95,74,1730,1287⟩

theorem width24_checked : width24.valid 15 95 bill = true := by decide +kernel

def width25 : WalkPrice := ⟨25,200,37,0,11,5,490,385,-167,6948,5074⟩

theorem width25_checked : width25.valid 15 95 bill = true := by decide +kernel

def width26 : WalkPrice := ⟨26,50,14,0,2,2,114,96,57,1744,1252⟩

theorem width26_checked : width26.valid 15 95 bill = true := by decide +kernel

def width27 : WalkPrice := ⟨27,50,18,0,2,2,105,95,-42,1737,1242⟩

theorem width27_checked : width27.valid 15 95 bill = true := by decide +kernel

def width28 : WalkPrice := ⟨28,50,21,0,2,2,98,93,-42,1730,1230⟩

theorem width28_checked : width28.valid 15 95 bill = true := by decide +kernel

def width29 : WalkPrice := ⟨29,2000,955,77,148,0,4452,5432,-290,68394,49754⟩

theorem width29_checked : width29.valid 15 95 bill = true := by decide +kernel

def width30 : WalkPrice := ⟨30,2000,1130,86,149,0,4275,5694,-79,68870,49138⟩

theorem width30_checked : width30.valid 15 95 bill = true := by decide +kernel

def width31 : WalkPrice := ⟨31,500,309,41,39,0,1393,1998,448,18293,12078⟩

theorem width31_checked : width31.valid 15 95 bill = true := by decide +kernel

def width32 : WalkPrice := ⟨32,200,127,17,15,0,555,805,715,7287,4806⟩

theorem width32_checked : width32.valid 15 95 bill = true := by decide +kernel

def width33 : WalkPrice := ⟨33,500,342,42,39,0,1340,2017,1744,18288,11789⟩

theorem width33_checked : width33.valid 15 95 bill = true := by decide +kernel

def width35 : WalkPrice := ⟨35,500,466,46,44,0,1007,1982,1429,17373,11924⟩

theorem width35_checked : width35.valid 15 95 bill = true := by decide +kernel

def width38 : WalkPrice := ⟨38,50,35,5,4,0,126,198,168,1698,1182⟩

theorem width38_checked : width38.valid 15 95 bill = true := by decide +kernel

def width39 : WalkPrice := ⟨39,200,137,29,17,0,418,815,794,5520,5564⟩

theorem width39_checked : width39.valid 15 95 bill = true := by decide +kernel

def price (s : Nat) : WalkPrice :=
  if s < 25 then width24 else if s < 26 then width25 else
  if s < 27 then width26 else if s < 28 then width27 else
  if s < 29 then width28 else if s < 30 then width29 else
  if s < 31 then width30 else if s < 32 then width31 else
  if s < 33 then width32 else if s < 35 then width33 else
  if s < 38 then width35 else if s < 39 then width38 else width39

theorem price_checked (s : Nat) : (price s).valid 15 95 bill = true := by
  unfold price
  split
  · exact width24_checked
  split
  · exact width25_checked
  split
  · exact width26_checked
  split
  · exact width27_checked
  split
  · exact width28_checked
  split
  · exact width29_checked
  split
  · exact width30_checked
  split
  · exact width31_checked
  split
  · exact width32_checked
  split
  · exact width33_checked
  split
  · exact width35_checked
  split
  · exact width38_checked
  exact width39_checked

end Erdos151.GeneralLower.PaidDeletion.Direct15
