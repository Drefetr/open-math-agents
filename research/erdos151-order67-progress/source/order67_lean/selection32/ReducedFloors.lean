import order67_lean.comparisonfloors.Tables

/-! The H26 and H32 consumers can dispense with the cap-nine floor 107 at
order 35. Erasure from order 34 and three rational supporting lines at
cap ten suffice. The weaker tail of the cap-twelve row only affects the
choice of local slack at H32. All H26 stopping floors survive unchanged. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

structure Nine34 : Prop where
  n29 : Floor 9 29 58
  n30 : Floor 9 30 66
  n31 : Floor 9 31 72
  n32 : Floor 9 32 79
  n33 : Floor 9 33 90
  n34 : Floor 9 34 99

private theorem zeroBill (F : Host) (P : Set67) :
    bill F P (fun _ => 0) = 0 := by
  apply Eq.trans _ total_zero
  apply total_congr
  intro i
  simp [keep]

/-- Summing a rational supporting line with the denominators cleared.
The final step rounds to an integer number of undirected edges. -/
private theorem fractional {r : List Nat} (p : Valid 9 r) {n b : Nat} {k a c : Int}
    (ok : price 9 n r (fun _ => 0) k a 1 c = true)
    (test : 0 ≤ a ∧ 0 ≤ k ∧ k * (2 * ((b : Int) - 1)) < (n : Int) * c) :
    Floor 10 n b := by
  intro F tf P cap sz
  have h := weighted p tf cap sz test.1 ok
  rw [zeroBill, Int.sub_zero, Int.one_mul, mass_edges] at h
  rw [mass_edges]
  apply Classical.byContradiction
  intro low
  have hi : 2 * edges (cut F P) ≤ 2 * ((b : Int) - 1) := by omega
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_trans h
    (Int.mul_le_mul_of_nonneg_left hi test.2.1)) test.2.2)

private def reduced9 : List Nat := [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,12,15,18,21,25,30,35,39,45,51,58,66,72,79,90,99,105,112,119,128,139,150,162,174,187,220]
private def lines9 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(1,10),(1,13),(2,14),(2,17),(2,20),(0,0),(0,0),(2,33),(2,38),(2,43),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(6,87),(6,96),(7,97),(6,114),(7,116),(8,117),(21,10)]
private theorem validReduced9 (h : Nine34) : Valid 9 reduced9 := by
  have n35 : Floor 9 35 105 := eraseStep h.n34 (by decide) (by decide)
  have n36 : Floor 9 36 112 := eraseStep n35 (by decide) (by decide)
  have n37 : Floor 9 37 119 := eraseStep n36 (by decide) (by decide)
  have items : Seeds 9 [(24,30),(25,35),(29,58),(30,66),(31,72),(32,79),(33,90),(34,99),(35,105),(36,112),(37,119)] := by
    apply nextSeed (validCore9 24)
    apply nextSeed (validCore9 25)
    apply nextSeed h.n29
    apply nextSeed h.n30
    apply nextSeed h.n31
    apply nextSeed h.n32
    apply nextSeed h.n33
    apply nextSeed h.n34
    apply nextSeed n35
    apply nextSeed n36
    apply nextSeed n37
    exact noSeeds
  exact iterate (lines := lines9) limitCore8 validCore8 items (by decide +kernel)

private def reduced10 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,13,16,19,22,25,30,34,39,45,49,55,61,68,75,83,92,101,110,119,127,138,148,157,165,174,183,195,207,220,234,249,312]
private def lines10 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(1,11),(1,14),(2,15),(2,18),(2,21),(1,27),(1,31),(2,33),(2,38),(3,39),(1,51),(3,49),(3,55),(3,61),(3,68),(3,76),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(8,98),(9,97),(9,104),(10,103),(8,128),(7,146),(8,148),(8,159),(7,180),(25,12)]
private theorem validReduced10 (h : Nine34) (g : Ten) : Valid 10 reduced10 := by
  have p := validReduced9 h
  have items : Seeds 10 [(37,101),(38,110),(39,119),(40,127),(41,138),(42,148)] := by
    apply nextSeed g.n37
    apply nextSeed g.n38
    apply nextSeed g.n39
    apply nextSeed (fractional (n := 40) (b := 127) (k := 284) (a := 8) (c := 1792) p
      (by decide +kernel) (by decide))
    apply nextSeed (fractional (n := 41) (b := 138) (k := 260) (a := 8) (c := 1740) p
      (by decide +kernel) (by decide))
    apply nextSeed (fractional (n := 42) (b := 148) (k := 178) (a := 6) (c := 1248) p
      (by decide +kernel) (by decide))
    exact noSeeds
  exact iterate (lines := lines10) limitCore9 p items (by decide +kernel)

private def reduced11 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,14,17,20,23,26,30,34,39,43,48,55,60,65,71,78,85,93,100,109,119,128,139,149,159,170,180,191,203,216,227,238,249,260,271,283,298,313,328,671]
private def lines11 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(1,12),(1,15),(2,16),(2,19),(2,22),(2,25),(1,31),(2,33),(3,34),(2,42),(1,51),(3,49),(2,57),(3,59),(3,65),(3,71),(3,78),(4,80),(4,87),(2,107),(4,104),(4,113),(4,122),(6,117),(6,126),(7,127),(4,159),(6,154),(7,156),(9,148),(10,148),(11,147),(10,165),(11,164),(9,193),(9,205),(9,217),(9,229),(30,11)]
private theorem validReduced11 (h : Nine34) (g : Ten) : Valid 11 reduced11 := by
  have items : Seeds 11 [] := by
    exact noSeeds
  exact iterate (lines := lines11) limitCore10 (validReduced10 h g) items (by decide +kernel)

def reduced12 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,15,18,21,24,27,30,35,39,43,48,52,58,64,71,76,82,88,96,103,110,119,128,136,146,157,167,178,190,201,213,225,237,250,261,275,289,303,319,333,347,360,374,388]
private def lines12 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(1,13),(1,16),(1,19),(2,20),(2,23),(2,26),(1,32),(1,36),(2,37),(2,42),(3,43),(2,51),(1,60),(2,63),(4,60),(4,65),(3,75),(2,86),(3,88),(4,90),(3,103),(4,105),(3,118),(4,121),(3,137),(5,133),(0,0),(4,160),(6,155),(6,165),(7,167),(6,186),(7,188),(9,180),(8,200),(7,221),(9,213),(8,236),(10,227),(10,238),(12,227),(12,238),(13,237)]
theorem validReduced12 (h : Nine34) (g : Ten) : Valid 12 reduced12 := by
  have items : Seeds 12 [(51,178)] := by
    apply nextSeed (at51 (validReduced11 h g) (by decide +kernel))
    exact noSeeds
  exact iterate (lines := lines12) limitCore11 (validReduced11 h g) items (by decide +kernel)

private def lines13 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(1,14),(1,17),(1,20),(2,21),(2,24),(2,27),(2,30),(1,36),(1,41),(2,42),(3,43),(2,51),(3,52),(1,64),(2,66),(3,68),(2,79),(4,76),(3,86),(4,87),(4,93),(3,106),(4,108),(5,109),(3,128),(4,131),(4,140),(5,142),(3,164),(5,160),(4,178),(6,173),(4,199),(6,194),(6,205),(6,217),(8,210),(7,231),(8,233),(9,235),(9,247)]
theorem validReduced13 (h : Nine34) (g : Ten) : Valid 13 strong13 := by
  have items : Seeds 13 [] := by
    exact noSeeds
  exact iterate (lines := lines13) (ambient 12) (validReduced12 h g) items (by decide +kernel)

end Erdos151.Order67.Selection32
