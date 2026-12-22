import order67_lean.host38.Bridge

namespace Erdos151.Order67.Host38.Tests
open Certificates Certificates.H38 Sparse

/-- Angle and clip have exactly the same price. Interchanging their indices
is invisible to the score but changes both actual incidence coordinates. -/
def swapped : Terms :=
  [(2,1),(350,-4),(5,4),(359,96),(586,-52),(596,104),(217,4),(154,9),(557,605992)]

theorem collision :
    mixed22.w 359 = mixed22.w 596 ∧
    mixed22.score (pack swapped) = mixed22.score mixed22.witness ∧
    pack swapped ≠ mixed22.witness ∧
    bill (unit 359) 13 (pack swapped) ≠ row reference 359 ∧
    bill (unit 596) 13 (pack swapped) ≠ row reference 596 := by decide +kernel

theorem reverse_sign :
    let bad := pack [(2,1),(350,4),(5,4),(596,96),(586,-52),(359,104),(217,4),
      (154,9),(557,605992)]
    bad ≠ mixed22.witness ∧ bill (unit 350) 13 bad = 4 ∧
    bill (unit 350) 13 mixed22.witness = -4 := by decide +kernel

theorem boundaries :
    ((12,100) : Int × Int) ∈ Root.table ∧ ((13,0) : Int × Int) ∉ Root.table ∧
    Root.fee = 218502 ∧ direct 1378 510 = 605992 ∧
    direct 1378 510 + 4 * Root.fee = 1000 * 1378 + 200 * 510 ∧
    direct 1378 510 + 4 * (Root.fee + 1) > 1000 * 1378 + 200 * 510 ∧
    entry [mixed22.witness,mixed22.witness] 557 = 1211984 ∧
    entry [mixed22.witness,mixed22.witness] 597 = 0 := by decide +kernel

example {allowed : Nat → Prop} {G : Net} {y : V} {xs : List Nat}
    (rest : Rest allowed G y 0 xs) : False := (Int.lt_irrefl _) rest.pos

end Erdos151.Order67.Host38.Tests
