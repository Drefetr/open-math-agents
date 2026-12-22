import order67_lean.comparisonfloors.Small

namespace Erdos151.Order67.ComparisonFloors
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def core9 : List Nat := [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,12,15,18,21,25,30,35,39,45,51,56,63,70,77,84,92,100,108,118,128,139,150,162,174,187,220]
private def linesCore9 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(1,10),(1,13),(2,14),(2,17),(2,20),(0,0),(0,0),(2,33),(2,38),(2,43),(4,40),(3,50),(3,56),(3,62),(5,58),(4,70),(5,71),(6,72),(5,86),(6,87),(6,96),(7,97),(6,114),(7,116),(8,117),(21,10)]
theorem validCore9 : Valid 9 core9 := by
  have items : Seeds 9 [(24,30),(25,35)] := by
    apply nextSeed (liftTwo (n := 24) (m := 29) (limitCore7) (validCore7) (limitCore8) (validCore8) (by decide +kernel))
    apply nextSeed (liftTwo (n := 25) (m := 34) (limitCore7) (validCore7) (limitCore8) (validCore8) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesCore9) (limitCore8) (validCore8) items (by decide +kernel)
theorem limitCore9 : Limit 9 43 := limit_of_floor ((validCore9) 44) (by decide +kernel)

def core10 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,13,16,19,22,25,30,35,40,45,49,55,61,68,74,81,88,96,104,112,120,130,140,149,159,170,182,194,207,220,234,249,312]
private def linesCore10 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(1,11),(1,14),(2,15),(2,18),(2,21),(1,27),(0,0),(0,0),(2,38),(3,39),(1,51),(3,49),(3,55),(4,56),(2,71),(4,68),(4,75),(5,76),(6,77),(6,84),(5,98),(5,106),(7,100),(7,108),(6,124),(7,126),(7,136),(7,146),(8,148),(8,159),(7,180),(25,12)]
theorem validCore10 : Valid 10 core10 := by
  have items : Seeds 10 [(27,35),(28,40)] := by
    apply nextSeed (liftTwo (n := 27) (m := 34) (limitCore8) (validCore8) (limitCore9) (validCore9) (by decide +kernel))
    apply nextSeed (liftTwo (n := 28) (m := 39) (limitCore8) (validCore8) (limitCore9) (validCore9) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesCore10) (limitCore9) (validCore9) items (by decide +kernel)
theorem limitCore10 : Limit 10 51 := limit_of_floor ((validCore10) 52) (by decide +kernel)

def core11 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,14,17,20,23,26,30,35,40,44,50,55,60,65,71,78,85,93,99,107,115,124,132,142,151,161,170,181,193,204,216,227,240,253,267,282,296,312,328,671]
private def linesCore11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(1,12),(1,15),(2,16),(2,19),(2,22),(2,25),(0,0),(0,0),(2,38),(2,43),(2,48),(3,49),(2,57),(3,59),(3,65),(3,71),(3,78),(5,74),(4,86),(5,87),(3,106),(5,102),(5,110),(6,111),(5,126),(7,120),(6,136),(6,146),(7,148),(8,149),(8,158),(6,186),(8,179),(7,200),(7,212),(9,204),(8,227),(9,229),(30,11)]
theorem validCore11 : Valid 11 core11 := by
  have items : Seeds 11 [(29,35),(30,40)] := by
    apply nextSeed (liftTwo (n := 29) (m := 34) (limitCore9) (validCore9) (limitCore10) (validCore10) (by decide +kernel))
    apply nextSeed (liftTwo (n := 30) (m := 39) (limitCore9) (validCore9) (limitCore10) (validCore10) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesCore11) (limitCore10) (validCore10) items (by decide +kernel)
theorem limitCore11 : Limit 11 60 := limit_of_floor ((validCore11) 61) (by decide +kernel)

def core12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,15,18,21,24,27,30,35,40,45,49,54,60,66,71,76,82,88,96,103,110,119,127,135,143,153,162,172,182,193,204,214,226,237,249,262,276,289,303,317,331,345,361,377]
private def linesCore12 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,13),(1,16),(1,19),(2,20),(2,23),(2,26),(1,32),(0,0),(0,0),(2,43),(3,44),(1,56),(2,58),(3,59),(4,60),(4,65),(3,75),(2,86),(3,88),(4,90),(3,103),(5,99),(3,117),(5,113),(5,121),(5,129),(6,131),(0,0),(5,156),(6,158),(7,159),(7,169),(8,170),(6,197),(6,208),(7,211),(8,213),(7,234),(9,226),(10,227),(9,249),(10,251),(10,264)]
theorem validCore12 : Valid 12 core12 := by
  have items : Seeds 12 [(32,40),(33,45),(52,182)] := by
    apply nextSeed (liftTwo (n := 32) (m := 39) (limitCore10) (validCore10) (limitCore11) (validCore11) (by decide +kernel))
    apply nextSeed (liftTwo (n := 33) (m := 44) (limitCore10) (validCore10) (limitCore11) (validCore11) (by decide +kernel))
    apply nextSeed (liftDeficit (n := 52) (m := 181) (k := 7) (w := 7) (t := 39) (c := 271) (budget := 3) (validCore11) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesCore12) (limitCore11) (validCore11) items (by decide +kernel)

def core13 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,19,22,25,28,31,35,40,45,49,54,59,64,70,76,82,88,93,100,106,113,122,130,137,146,155,164,174,183,192,203,214,224,236,247,260,272,285,296,310,324]
private def linesCore13 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(1,14),(1,17),(1,20),(2,21),(2,24),(2,27),(2,30),(0,0),(0,0),(2,43),(2,48),(3,49),(2,57),(1,66),(2,68),(3,70),(4,71),(4,76),(3,86),(4,87),(4,93),(3,106),(4,108),(5,109),(3,128),(4,131),(5,133),(5,141),(5,149),(5,157),(5,167),(6,169),(6,178),(5,196),(7,190),(6,209),(7,211),(7,222),(9,214),(7,244),(8,246)]
theorem validCore13 : Valid 13 core13 := by
  have items : Seeds 13 [(34,40),(35,45)] := by
    apply nextSeed (liftTwo (n := 34) (m := 39) (limitCore11) (validCore11) (ambient 12) (validCore12) (by decide +kernel))
    apply nextSeed (liftTwo (n := 35) (m := 44) (limitCore11) (validCore11) (ambient 12) (validCore12) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := linesCore13) (ambient 12) (validCore12) items (by decide +kernel)

theorem elementary67 : Floor 13 67 324 := validCore13 67

end Erdos151.Order67.ComparisonFloors
