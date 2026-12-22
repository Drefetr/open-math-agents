import order67_lean.comparisonfloors.Core

namespace Erdos151.Order67.ComparisonFloors
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def strong9 : List Nat := [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,12,15,18,21,25,30,35,39,45,51,58,66,72,79,90,99,107,114,119,128,139,150,162,174,187,220]
private def linesStrong9 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(1,10),(1,13),(2,14),(2,17),(2,20),(0,0),(0,0),(2,33),(2,38),(2,43),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(6,87),(6,96),(7,97),(6,114),(7,116),(8,117),(21,10)]
theorem validStrong9 (h : Nine) : Valid 9 strong9 := by
  have items : Seeds 9 [(24,30),(25,35),(29,58),(30,66),(31,72),(32,79),(33,90),(34,99),(35,107),(36,114),(37,119)] := by
    apply nextSeed (liftTwo (n := 24) (m := 29) (limitCore7) (validCore7) (limitCore8) (validCore8) (by decide +kernel))
    apply nextSeed (liftTwo (n := 25) (m := 34) (limitCore7) (validCore7) (limitCore8) (validCore8) (by decide +kernel))
    apply nextSeed (h.n29)
    apply nextSeed (h.n30)
    apply nextSeed (h.n31)
    apply nextSeed (h.n32)
    apply nextSeed (h.n33)
    apply nextSeed (h.n34)
    apply nextSeed (h.n35)
    apply nextSeed (h.n36)
    apply nextSeed (h.n37)
    exact noSeeds
  exact iterate (lines := linesStrong9) (limitCore8) (validCore8) items (by decide +kernel)
theorem limitStrong9 (h : Nine) : Limit 9 43 := limit_of_floor ((validStrong9 h) 44) (by decide +kernel)

def strong10 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,13,16,19,22,25,30,34,39,45,49,55,61,68,75,83,92,101,110,119,127,138,149,159,169,177,183,195,207,220,234,249,312]
private def linesStrong10 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(1,11),(1,14),(2,15),(2,18),(2,21),(1,27),(1,31),(2,33),(2,38),(3,39),(1,51),(3,49),(3,55),(3,61),(3,68),(3,76),(0,0),(0,0),(0,0),(2,114),(4,111),(6,106),(7,107),(8,107),(10,98),(11,95),(8,128),(7,146),(8,148),(8,159),(7,180),(25,12)]
theorem validStrong10 (h : Nine) (g : Ten) : Valid 10 strong10 := by
  have items : Seeds 10 [(37,101),(38,110),(39,119)] := by
    apply nextSeed (g.n37)
    apply nextSeed (g.n38)
    apply nextSeed (g.n39)
    exact noSeeds
  exact iterate (lines := linesStrong10) (limitStrong9 h) (validStrong9 h) items (by decide +kernel)
theorem limitStrong10 (h : Nine) (g : Ten) : Limit 10 51 := limit_of_floor ((validStrong10 h g) 52) (by decide +kernel)

def strong11 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,14,17,20,23,26,30,34,39,43,48,55,60,65,71,78,85,93,100,109,119,128,139,149,159,170,180,191,203,216,229,241,254,265,275,283,298,313,328,671]
private def linesStrong11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(1,12),(1,15),(2,16),(2,19),(2,22),(2,25),(1,31),(2,33),(3,34),(2,42),(1,51),(3,49),(2,57),(3,59),(3,65),(3,71),(3,78),(4,80),(4,87),(2,107),(4,104),(4,113),(4,122),(6,117),(6,126),(7,127),(4,159),(6,154),(7,156),(8,158),(9,159),(9,169),(11,159),(13,147),(9,193),(9,205),(9,217),(9,229),(30,11)]
theorem validStrong11 (h : Nine) (g : Ten) : Valid 11 strong11 := by
  have items : Seeds 11 [] := by
    exact noSeeds
  exact iterate (lines := linesStrong11) (limitStrong10 h g) (validStrong10 h g) items (by decide +kernel)
theorem limitStrong11 (h : Nine) (g : Ten) : Limit 11 60 := limit_of_floor ((validStrong11 h g) 61) (by decide +kernel)

def strong12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,15,18,21,24,27,30,35,39,43,48,52,58,64,71,76,82,88,96,103,110,119,128,136,146,157,167,178,190,201,213,225,237,250,261,275,289,303,319,334,350,365,381,396]
private def linesStrong12 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,13),(1,16),(1,19),(2,20),(2,23),(2,26),(1,32),(1,36),(2,37),(2,42),(3,43),(2,51),(1,60),(2,63),(4,60),(4,65),(3,75),(2,86),(3,88),(4,90),(3,103),(4,105),(3,118),(4,121),(3,137),(5,133),(0,0),(4,160),(6,155),(6,165),(7,167),(6,186),(7,188),(9,180),(8,200),(7,221),(9,213),(8,236),(9,238),(10,240),(11,241),(10,265),(14,230)]
theorem validStrong12 (h : Nine) (g : Ten) : Valid 12 strong12 := by
  have items : Seeds 12 [(51,178)] := by
    apply nextSeed (at51 (validStrong11 h g) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesStrong12) (limitStrong11 h g) (validStrong11 h g) items (by decide +kernel)

def strong13 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,19,22,25,28,31,35,39,44,48,52,57,62,68,74,80,88,93,100,106,113,122,130,137,146,155,165,175,185,195,208,219,231,243,256,270,282,296,310,324,338]
private def linesStrong13 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(1,14),(1,17),(1,20),(2,21),(2,24),(2,27),(2,30),(1,36),(1,41),(2,42),(3,43),(2,51),(3,52),(1,64),(2,66),(3,68),(2,79),(4,76),(3,86),(4,87),(4,93),(3,106),(4,108),(5,109),(3,128),(4,131),(4,140),(5,142),(3,164),(5,160),(4,178),(6,173),(4,199),(6,194),(6,205),(6,217),(8,210),(7,231),(8,233),(9,235),(9,247)]
theorem validStrong13 (h : Nine) (g : Ten) : Valid 13 strong13 := by
  have items : Seeds 13 [] := by
    exact noSeeds
  exact iterate (lines := linesStrong13) (ambient 12) (validStrong12 h g) items (by decide +kernel)

end Erdos151.Order67.ComparisonFloors
